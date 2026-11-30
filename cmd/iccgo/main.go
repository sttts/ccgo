// iccgo is the interactive ccgo interpreter.
package main

import (
	"errors"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"github.com/sttts/ccgo/interpreter"
	"github.com/sttts/ccgo/typecheck"
)

func main() {
	check := flag.Bool("check", false, "type-check files, allowing open goals")
	standalone := flag.Bool("standalone", false, "check each input independently of any surrounding ccgo.mod")
	flag.Usage = func() {
		fmt.Fprintln(flag.CommandLine.Output(), "Usage: iccgo [file.ccgo]\n       iccgo -check [-standalone] file.ccgo ...")
		flag.PrintDefaults()
	}
	flag.Parse()
	if *check {
		if flag.NArg() == 0 {
			flag.Usage()
			os.Exit(2)
		}
		status := 0
		for _, filename := range flag.Args() {
			if err := checkFile(filename, *standalone); err != nil {
				fmt.Fprintln(os.Stderr, err)
				status = 1
			}
		}
		os.Exit(status)
	}

	if *standalone || flag.NArg() > 1 {
		flag.Usage()
		os.Exit(2)
	}
	session := interpreter.New()
	if flag.NArg() == 1 {
		loaded, err := load(flag.Arg(0))
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		session = loaded
	}
	if err := interpreter.REPL(os.Stdin, os.Stdout, session); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

type inputFile struct {
	name   string
	source []byte
	files  map[string][]byte
}

func load(filename string) (*interpreter.Session, error) {
	file, err := readFile(filename, false)
	if err != nil {
		return nil, err
	}
	return interpreter.Open(file.name, file.source, file.files)
}

func checkFile(filename string, standalone bool) error {
	file, err := readFile(filename, standalone)
	if err != nil {
		return err
	}

	// Use the same checking entry points as the playground's loose files and projects.
	var result *typecheck.Result
	if file.files == nil {
		result = typecheck.Check(file.name, file.source)
	} else {
		module, err := typecheck.NewModule(file.files)
		if err != nil {
			return fmt.Errorf("%s: %w", filename, err)
		}
		result = module.Check(file.name, file.source)
	}

	var problems []error
	for _, diagnostic := range result.Diagnostics {
		if diagnostic.Severity == "error" {
			pos := diagnostic.Span.Start
			pos.Filename = filename
			problems = append(problems, fmt.Errorf("%s: %s", pos, diagnostic.Message))
		}
	}
	if len(problems) > 0 {
		return errors.Join(problems...)
	}
	if result.Status != typecheck.Checked && result.Status != typecheck.Incomplete {
		return fmt.Errorf("%s: %s", filename, result.Status)
	}
	fmt.Printf("%s: %s (open goals: %d)\n", filename, result.Status, len(result.Goals))
	return nil
}

func readFile(filename string, standalone bool) (*inputFile, error) {
	absolute, err := filepath.Abs(filename)
	if err != nil {
		return nil, err
	}
	source, err := os.ReadFile(absolute)
	if err != nil {
		return nil, err
	}
	if len(source) > 8<<20 {
		return nil, fmt.Errorf("source exceeds the 8 MiB limit")
	}
	input := &inputFile{name: absolute, source: source}
	if standalone {
		return input, nil
	}

	for root := filepath.Dir(absolute); ; root = filepath.Dir(root) {
		if _, err := os.Stat(filepath.Join(root, "ccgo.mod")); err == nil {
			files := map[string][]byte{}
			total := 0
			err := filepath.WalkDir(root, func(name string, entry fs.DirEntry, err error) error {
				if err != nil {
					return err
				}
				if entry.IsDir() {
					if entry.Name() == ".git" || entry.Name() == "node_modules" {
						return filepath.SkipDir
					}
					return nil
				}
				relative, err := filepath.Rel(root, name)
				if err != nil || relative != "ccgo.mod" && !strings.HasSuffix(relative, ".ccgo") {
					return err
				}
				text, err := os.ReadFile(name)
				if err != nil {
					return err
				}
				total += len(text)
				if len(text) > 8<<20 || total > 32<<20 {
					return fmt.Errorf("module exceeds the source size limits")
				}
				files[filepath.ToSlash(relative)] = text
				return nil
			})
			if err != nil {
				return nil, err
			}
			relative, err := filepath.Rel(root, absolute)
			if err != nil {
				return nil, err
			}
			input.name = filepath.ToSlash(relative)
			input.files = files
			return input, nil
		} else if !os.IsNotExist(err) {
			return nil, err
		}
		if filepath.Dir(root) == root {
			break
		}
	}
	return input, nil
}
