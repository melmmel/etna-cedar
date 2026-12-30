import Cedar.Spec
import Cedar.Validation


namespace BenchInput

/-- The input of `Cedar.Spec.isAuthorized`. -/
abbrev Cedar_Spec_isAuthorized := (Cedar.Spec.Request) × (Cedar.Spec.Entities) × (Cedar.Spec.Policies)

/-- The input of `Cedar.Validation.validate`. -/
abbrev Cedar_Validation_validate := (Cedar.Spec.Policies) × (Cedar.Validation.Schema)

/-- The input of `Cedar.Validation.validateWithLevel`. -/
abbrev Cedar_Validation_validateWithLevel := (Cedar.Spec.Policies) × (Cedar.Validation.Schema) × (Nat)

end BenchInput

-- Each entry point's input and result types have `Repr`.
example : Repr ((Cedar.Spec.Request) × (Cedar.Spec.Entities) × (Cedar.Spec.Policies)) := inferInstance
example : Repr (Cedar.Spec.Response) := inferInstance
example : Repr ((Cedar.Spec.Policies) × (Cedar.Validation.Schema)) := inferInstance
example : Repr (Cedar.Validation.ValidationResult) := inferInstance
example : Repr ((Cedar.Spec.Policies) × (Cedar.Validation.Schema) × (Nat)) := inferInstance
example : Repr (Cedar.Validation.ValidationResult) := inferInstance
