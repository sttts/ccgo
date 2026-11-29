package typecheck

import "testing"

func TestMarkedDecreasingParameterKeepsOrdinaryArity(t *testing.T) {
	checked(t, naturalNumbers+`func Add(n rec Nat,m Nat) Nat {
 return switch n {case Nat{Zero:_}:m;case Nat{Succ:k}:Nat{Succ:Add(k,m)}}
}
func Acc(n rec Nat,m Nat) Nat {
 return switch n {case Nat{Zero:_}:m;case Nat{Succ:k}:Acc(k,Nat{Succ:m})}
}
var expected func(Nat,Nat) Nat=Add
var result [switch Acc(two,one) {case Nat{Succ:Nat{Succ:Nat{Succ:Nat{Zero:_}}}}:0;default:1}]int=[0]int{}
`)
	for _, body := range []string{
		`func Bad(n rec Nat) Nat {return Bad(n)}`,
		`func Bad(n rec Nat) Nat {return Bad(Nat{Succ:n})}`,
		`func Bad(n rec Nat,m Nat) Nat {return switch m {case Nat{Zero:_}:n;case Nat{Succ:k}:Bad(n,k)}}`,
		`func Bad(n rec Nat,m rec Nat) Nat {return n}`,
		`func Bad(n rec int) int {return n}`,
	} {
		if r := Check("rec.ccgo", []byte(naturalNumbers+body)); r.Status != Invalid {
			t.Fatalf("bad annotation accepted: %s", body)
		}
	}
}
