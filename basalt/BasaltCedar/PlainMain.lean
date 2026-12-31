import Basalt.Combinators
import Basalt.Fuzz.SampleLog
import Basalt.IO.Backend
import BasaltCedar.Gens
import BasaltCedar.Props
import BasaltCedar.Rescue
import BasaltCedar.BytesBackend

/-!
# The `basalt_plain` executable

`basalt_fuzz`'s properties under uninstrumented random testing, the fair baseline for its backends:
`basalt_plain --backend=io <property> [-runs=N] [-seed=N] [-max_total_time=S]`. `--backend=record`
is Basalt's logged random testing, for measurement runs.
-/

open Basalt.PBT

namespace BasaltCedar

/-- Fail with the input's `repr` (one line) and the property's reason. -/
def report [Repr α] [Monad G] (x : α) : Except String Unit → PropM G Unit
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

/-- Random testing at `IO`, seeded and time-limited by `basalt_fuzz`'s flags. -/
def plainBackend : Basalt.PBT.Backend where
  name := "io"
  campaign T argv := do
    if let some n := (Basalt.PBT.flagValue? argv "-seed=").bind String.toNat? then
      if n != 0 then ioGen.set (SplitMix.ofSeed n.toUInt64)
    Basalt.PBT.campaign "IO" (Basalt.PBT.runProp (T IO)) (Basalt.PBT.runsOf argv)
      (Basalt.PBT.discardRatioOf argv) (Basalt.PBT.maxSecondsOf argv)

def main (args : List String) : IO Unit :=
  Basalt.PBT.dispatch "basalt_plain" BasaltCedar.props args [plainBackend, Basalt.Fuzz.recordBackend, BytesCtl.backend]
