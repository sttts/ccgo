package typecheck_test

import (
	"fmt"

	"github.com/sttts/ccgo/typecheck"
)

func ExampleCheck() {
	result := typecheck.Check("example.ccgo", []byte(`func Identity(T Type, value T) T { return ? }
var wrong int = "text"
var later int = 42
`))
	goal := result.Goals[0]
	fmt.Println("expected:", goal.Expected)
	for _, binding := range goal.Context {
		fmt.Println(binding.Name+":", binding.Type)
	}
	for _, binding := range result.Bindings {
		fmt.Println(binding.Name+":", binding.Status)
	}
	// Output:
	// expected: T
	// T: Type(0)
	// value: T
	// Identity: incomplete
	// wrong: invalid
	// later: checked
}
