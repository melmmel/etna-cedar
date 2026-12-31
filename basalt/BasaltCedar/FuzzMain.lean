import Basalt.Combinators
import Basalt.Fuzz.Measure
import Basalt.Fuzz.Runner
import Basalt.IO.Backend
import BasaltCedar.Gens
import BasaltCedar.Props
import BasaltCedar.Rescue

/-!
# The `basalt_fuzz` executable

The workload's properties, run by Basalt's backends:
`basalt_fuzz [--backend=…] <property> [flags]` (Basalt's `fuzz-run/README.md`). Built by Basalt's
`fuzz-run/build.sh`, never by `lake build`, since it links libFuzzer.

A failure's message is the input's `repr` on one line, then the property's reason on the next, so
that the runner can read the input back even when it holds `: `.
-/

open Basalt.PBT

namespace BasaltCedar

/-- With `BASALT_DESCRIBE` set, every test fails with `<pass|fail> <inputs>`, the inputs a JSON
array of their `repr`s, so that a replay by Basalt's `measure` backend reports every test's inputs. -/
initialize describeMode : Bool ← return (← IO.getEnv "BASALT_DESCRIBE").isSome

/-- `s` as a JSON string. -/
def jsonStr (s : String) : String :=
  "\"" ++ s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.toNat < 32 then acc ++ "\\u00" ++ (if c.toNat < 16 then "0" else "") ++
      String.ofList (Nat.toDigits 16 c.toNat)
    else acc.push c) "" ++ "\""

/-- Fail with the input's `repr` (one line) and the property's reason. -/
def report [Repr α] [Monad G] (x : α) (r : Except String Unit) : PropM G Unit :=
  if describeMode then
    throw (.fail s!"{if r matches .ok () then "pass" else "fail"} [{jsonStr ((repr x).pretty 1000000)}]")
  else match r with
  | .ok () => pure ()
  | .error e => throw (.fail s!"{(repr x).pretty 1000000}\n{e}")

/-- A property of `isAuthorized` on well-defined requests, entities and policies (domain
`isAuthorizedWellDefined`). -/
def onAuthz (p : BenchInput.Cedar_Spec_isAuthorized → Except String Unit) : Property :=
  fun G _ => do
    let x ← BenchGens.isAuthorizedWellDefined (G := G)
    assume (BenchDomains.isAuthorizedWellDefined x)
    report x (p x)

/-- A property of `validate` on well-defined policies and schemas (domain `validateWellDefined`). -/
def onValidate (p : BenchInput.Cedar_Validation_validate → Except String Unit) : Property :=
  fun G _ => do
    let x ← BenchGens.validateWellDefined (G := G)
    assume (BenchDomains.validateWellDefined x)
    report x (p x)

/-! The properties. (`property_<name>` is the name `etna workload check` looks for.) -/

/-- S4: `isAuthorized` agrees with a model of the authorization rules. Detects
`decimal_negative_fraction_84fe9c6_1`, `decimal_underscore_accepted_a0c5812_1` and
`ipaddr_underscore_accepted_682fa85_1`. -/
def property_authz_model : Property := onAuthz BenchProps.authzModel

/-- S4: the same, on policies that call an extension function. Detects
`decimal_negative_fraction_84fe9c6_1`, `decimal_underscore_accepted_a0c5812_1` and
`ipaddr_underscore_accepted_682fa85_1`. -/
def property_authz_call : Property := onAuthz BenchProps.authzCall

/-- S4: the same, on policies that call an IP address function. Detects
`ipaddr_underscore_accepted_682fa85_1`. -/
def property_authz_ip : Property := onAuthz BenchProps.authzIp

/-- S7: `validate` agrees with a model of the validator. Detects
`decimal_underscore_accepted_a0c5812_1` and `ipaddr_underscore_accepted_682fa85_1`. -/
def property_validate_model : Property := onValidate BenchProps.validateModel

/-- S7: the same, on policies that use a variable or a literal. Detects
`decimal_underscore_accepted_a0c5812_1` and `ipaddr_underscore_accepted_682fa85_1`. -/
def property_validate_declared : Property := onValidate BenchProps.validateDeclared

/-- S7: the same, on policies that call an extension function. Detects
`decimal_underscore_accepted_a0c5812_1` and `ipaddr_underscore_accepted_682fa85_1`. -/
def property_validate_type_call : Property := onValidate BenchProps.validateTypeCall

/-- S7, S3, S4: a policy that `validate` reports as impossible is satisfied by no request and
entities built from the schema. Detects `validator_action_ancestor_type_d7ab5ab_1`. -/
def property_validate_impossible_never_true : Property :=
  onValidate BenchProps.validateImpossibleNeverTrue

/-- The properties, by the names Etna uses. -/
def props : List (String × Property) :=
  [("AuthzModel", property_authz_model),
   ("AuthzCall", property_authz_call),
   ("AuthzIp", property_authz_ip),
   ("ValidateModel", property_validate_model),
   ("ValidateDeclared", property_validate_declared),
   ("ValidateTypeCall", property_validate_type_call),
   ("ValidateImpossibleNeverTrue", property_validate_impossible_never_true)]

end BasaltCedar

def main (args : List String) : IO Unit :=
  Basalt.PBT.dispatch "basalt_fuzz" BasaltCedar.props args
