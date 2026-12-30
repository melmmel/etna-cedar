import BasaltCedar.InputTypes

namespace BenchDomains

/-! ## Helpers: well-formed (strictly sorted) sets and maps (S1.2) -/

/-- A list strictly increasing under `<` (sorted and duplicate-free). -/
def strictSorted {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictSorted (b :: rest)

/-- Keys of an association list strictly increasing. -/
def keysStrictSorted {α β : Type} [LT α] [DecidableRel (α := α) (· < ·)] (l : List (α × β)) : Bool :=
  strictSorted (l.map (·.1))

def setWF {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] : Cedar.Data.Set α → Bool
  | .mk l => strictSorted l

def mapKeysWF {α β : Type} [LT α] [DecidableRel (α := α) (· < ·)] : Cedar.Data.Map α β → Bool
  | .mk l => keysStrictSorted l

def setList {α : Type} : Cedar.Data.Set α → List α
  | .mk l => l

def mapList {α β : Type} : Cedar.Data.Map α β → List (α × β)
  | .mk l => l

/-! ## Values (nested sets and records) -/

mutual
def valueWF : Cedar.Spec.Value → Bool
  | .prim _ => true
  | .ext _ => true
  | .set (.mk l) => strictSorted l && valueListWF l          -- C1
  | .record (.mk l) => keysStrictSorted l && valuePairsWF l  -- C1
def valueListWF : List Cedar.Spec.Value → Bool
  | [] => true
  | v :: vs => valueWF v && valueListWF vs
def valuePairsWF : List (Cedar.Spec.Attr × Cedar.Spec.Value) → Bool
  | [] => true
  | (_, v) :: vs => valueWF v && valuePairsWF vs
end

def valueMapWF (m : Cedar.Data.Map Cedar.Spec.Attr Cedar.Spec.Value) : Bool :=
  match m with
  | .mk l => keysStrictSorted l && valuePairsWF l  -- C1

def requestWF (r : Cedar.Spec.Request) : Bool :=
  valueMapWF r.context  -- C1

def entityDataWF (d : Cedar.Spec.EntityData) : Bool :=
  valueMapWF d.attrs &&   -- C1
  setWF d.ancestors &&    -- C1
  valueMapWF d.tags       -- C1

def entitiesWF (es : Cedar.Spec.Entities) : Bool :=
  mapKeysWF es && (mapList es).all (fun p => entityDataWF p.2)  -- C1

/-- Ancestor sets transitively closed (S2.5). -/
def entitiesTransitive (es : Cedar.Spec.Entities) : Bool :=
  let l := mapList es
  l.all fun (_, d) =>
    (setList d.ancestors).all fun a =>
      match l.find? (fun q => q.1 == a) with
      | some (_, da) => (setList da.ancestors).all fun b => (setList d.ancestors).contains b
      | none => true

/-! ## Schemas -/

mutual
def cedarTypeWF : Cedar.Validation.CedarType → Bool
  | .bool _ => true
  | .int => true
  | .string => true
  | .entity _ => true
  | .ext _ => true
  | .set t => cedarTypeWF t
  | .record (.mk l) => keysStrictSorted l && qualPairsWF l  -- C5
def qualPairsWF : List (Cedar.Spec.Attr × Cedar.Validation.Qualified Cedar.Validation.CedarType) → Bool
  | [] => true
  | (_, .optional t) :: rest => cedarTypeWF t && qualPairsWF rest
  | (_, .required t) :: rest => cedarTypeWF t && qualPairsWF rest
end

def recordTypeWF (r : Cedar.Validation.RecordType) : Bool :=
  match r with
  | .mk l => keysStrictSorted l && qualPairsWF l  -- C5

def entitySchemaEntryWF : Cedar.Validation.EntitySchemaEntry → Bool
  | .standard e =>
      setWF e.ancestors && recordTypeWF e.attrs &&  -- C5
      (match e.tags with | some t => cedarTypeWF t | none => true)
  | .enum eids => setWF eids  -- C5

def actionEntryWF (a : Cedar.Validation.ActionSchemaEntry) : Bool :=
  setWF a.appliesToPrincipal && setWF a.appliesToResource &&  -- C5
  setWF a.ancestors && recordTypeWF a.context                 -- C5

def schemaWF (s : Cedar.Validation.Schema) : Bool :=
  mapKeysWF s.ets && (mapList s.ets).all (fun p => entitySchemaEntryWF p.2) &&   -- C5
  mapKeysWF s.acts && (mapList s.acts).all (fun p => actionEntryWF p.2)          -- C5

/-- The schema yields at least one environment (S7). -/
def schemaHasEnv (s : Cedar.Validation.Schema) : Bool :=
  (mapList s.acts).any fun (_, a) =>
    !(setList a.appliesToPrincipal).isEmpty && !(setList a.appliesToResource).isEmpty

/-! ## Expressions -/

mutual
def exprAll (p : Cedar.Spec.Expr → Bool) : Cedar.Spec.Expr → Bool
  | e@(.lit _) => p e
  | e@(.var _) => p e
  | e@(.ite c t f) => p e && exprAll p c && exprAll p t && exprAll p f
  | e@(.and a b) => p e && exprAll p a && exprAll p b
  | e@(.or a b) => p e && exprAll p a && exprAll p b
  | e@(.unaryApp _ a) => p e && exprAll p a
  | e@(.binaryApp _ a b) => p e && exprAll p a && exprAll p b
  | e@(.getAttr a _) => p e && exprAll p a
  | e@(.hasAttr a _) => p e && exprAll p a
  | e@(.extHasAttr a _ _) => p e && exprAll p a
  | e@(.set ls) => p e && exprListAll p ls
  | e@(.record m) => p e && exprPairsAll p m
  | e@(.call _ args) => p e && exprListAll p args
def exprListAll (p : Cedar.Spec.Expr → Bool) : List Cedar.Spec.Expr → Bool
  | [] => true
  | x :: xs => exprAll p x && exprListAll p xs
def exprPairsAll (p : Cedar.Spec.Expr → Bool) : List (Cedar.Spec.Attr × Cedar.Spec.Expr) → Bool
  | [] => true
  | (_, x) :: xs => exprAll p x && exprPairsAll p xs
end

def policiesAll (p : Cedar.Spec.Expr → Bool) (ps : Cedar.Spec.Policies) : Bool :=
  ps.all fun pol => pol.condition.all fun c => exprAll p c.body

/-- Documented number of arguments of an extension function (S2.11). -/
def arityOK (f : Cedar.Spec.ExtFun) (n : Nat) : Bool :=
  match f with
  | .isInRange => 1 ≤ n
  | .lessThan | .lessThanOrEqual | .greaterThan | .greaterThanOrEqual
  | .offset | .durationSince => n == 2
  | _ => n == 1

def digitVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else none

def num2 (a b : Char) : Option Nat := do
  let x ← digitVal a
  let y ← digitVal b
  pure (10 * x + y)

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def monthLen (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- `YYYY-MM-DD` prefix of a string, as (year, month, day). -/
def datePrefix (s : String) : Option (Nat × Nat × Nat) :=
  match s.toList with
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: _ => do
      let ya ← num2 y1 y2
      let yb ← num2 y3 y4
      let m ← num2 m1 m2
      let d ← num2 d1 d2
      pure (100 * ya + yb, m, d)
  | _ => none

/-- Month in 01–12 and day in 01–31 but beyond the month's length (S2.11.3). -/
def dayBeyondMonth (s : String) : Bool :=
  match datePrefix s with
  | some (y, m, d) => 1 ≤ m && m ≤ 12 && d ≤ 31 && d > monthLen y m
  | none => false

/-- Node check shared by all domains. -/
def nodeCommonOK : Cedar.Spec.Expr → Bool
  | .record m => strictSorted ((m.map (·.1)).mergeSort (fun a b => decide (a ≤ b)))  -- C2
  | .call f args =>
      arityOK f args.length &&  -- C3
      (match f, args with
       | .datetime, [.lit (.string s)] => !dayBeyondMonth s  -- C4
       | _, _ => true)
  | _ => true

/-! ## Domains -/

def isAuthorizedAny : BenchInput.Cedar_Spec_isAuthorized → Bool := fun _ => true

def isAuthorizedWellDefined : BenchInput.Cedar_Spec_isAuthorized → Bool
  | (req, es, ps) =>
      requestWF req &&             -- C1
      entitiesWF es &&             -- C1
      entitiesTransitive es &&     -- C6
      policiesAll nodeCommonOK ps  -- C2 C3 C4

def validateAny : BenchInput.Cedar_Validation_validate → Bool := fun _ => true

def validateWellDefined : BenchInput.Cedar_Validation_validate → Bool
  | (ps, schema) =>
      schemaWF schema &&                          -- C5
      policiesAll nodeCommonOK ps &&              -- C2 C3 C4
      (ps.isEmpty || schemaHasEnv schema)         -- C11

def validateWithLevelAny : BenchInput.Cedar_Validation_validateWithLevel → Bool := fun _ => true

def validateWithLevelWellDefined : BenchInput.Cedar_Validation_validateWithLevel → Bool
  | (ps, schema, _) =>
      schemaWF schema &&                          -- C5
      policiesAll nodeCommonOK ps &&              -- C2 C3 C4
      (ps.isEmpty || schemaHasEnv schema)         -- C11

end BenchDomains
