// iccgo is the interactive ccgo interpreter.
package main

import (
	"flag"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"github.com/sttts/ccgo/interpreter"
)

func main() {
	flag.Usage = func() {
		fmt.Fprintln(flag.CommandLine.Output(), "Usage: iccgo [file.ccgo]\n\nStart a REPL, optionally preloading a checked file and its local ccgo.mod module.")
	}
	flag.Parse()
	if flag.NArg() > 1 {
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

func load(filename string) (*interpreter.Session, error) {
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
			return interpreter.Open(filepath.ToSlash(relative), source, files)
		} else if !os.IsNotExist(err) {
			return nil, err
		}
		if filepath.Dir(root) == root {
			break
		}
	}
	return interpreter.Open(absolute, source, nil)
}
