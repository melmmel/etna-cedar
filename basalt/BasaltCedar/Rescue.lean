import BasaltCedar.Props

namespace BenchProps

/-! ## S7: a policy reported as `.impossiblePolicy` is never true (S3, S4)

S7 "Result": `.impossiblePolicy pid`, for a policy whose type is `.bool .ff` (always false) in
every environment. So when `validate` reports it for a policy, then in each environment of the
schema (S7 "Environments") no request of that environment, with entities that conform to the
schema, may satisfy the policy (S3), which `isAuthorized` on that one policy shows (S4).

The request and the entities are built from the input only:
- the action is the environment's action; the principal and the resource are entities of the
  environment's types that the schema declares (S5.2): those the policy itself names, and one
  named after its type;
- the context has the action's context type; the principal and the resource have the attributes
  their type declares and, for each string literal of the policy, a tag of the declared tag type;
- every action of the schema is an entity with the ancestors the schema gives it.

Numbers in the built values are computed from the lengths of the input's names. -/

/-! ## Helpers

This file uses nothing from `BasaltCedar.Props`: every helper it needs is defined here,
under a name that starts with `rescue`. -/

def rescueSetL {α : Type} : Cedar.Data.Set α → List α
  | .mk l => l

def rescueMapL {α β : Type} : Cedar.Data.Map α β → List (α × β)
  | .mk l => l

def rescueMapKeys {α β : Type} (m : Cedar.Data.Map α β) : List α := (rescueMapL m).map (·.1)

def rescueLookupL {α β : Type} [BEq α] (m : Cedar.Data.Map α β) (k : α) : Option β :=
  ((rescueMapL m).find? (fun q => q.1 == k)).map (·.2)

/-- The strings sorted and without duplicates. -/
def rescueNorm (l : List String) : List String :=
  (l.mergeSort (fun a b => !(decide (b < a)))).eraseDups

def rescueCheck (b : Bool) (msg : Unit → String) : Except String Unit :=
  if b then .ok () else .error (msg ())

def rescueAllE {α : Type} (l : List α) (f : α → Except String Unit) : Except String Unit :=
  l.forM f

mutual
/-- Every sub-expression of an expression, the expression itself included. -/
def rescueSubs : Cedar.Spec.Expr → List Cedar.Spec.Expr
  | e@(.lit _) => [e]
  | e@(.var _) => [e]
  | e@(.ite c t f) => e :: (rescueSubs c ++ rescueSubs t ++ rescueSubs f)
  | e@(.and a b) => e :: (rescueSubs a ++ rescueSubs b)
  | e@(.or a b) => e :: (rescueSubs a ++ rescueSubs b)
  | e@(.unaryApp _ a) => e :: rescueSubs a
  | e@(.binaryApp _ a b) => e :: (rescueSubs a ++ rescueSubs b)
  | e@(.getAttr a _) => e :: rescueSubs a
  | e@(.hasAttr a _) => e :: rescueSubs a
  | e@(.extHasAttr a _ _) => e :: rescueSubs a
  | e@(.set ls) => e :: rescueSubsList ls
  | e@(.record m) => e :: rescueSubsPairs m
  | e@(.call _ args) => e :: rescueSubsList args
def rescueSubsList : List Cedar.Spec.Expr → List Cedar.Spec.Expr
  | [] => []
  | x :: xs => rescueSubs x ++ rescueSubsList xs
def rescueSubsPairs : List (Cedar.Spec.Attr × Cedar.Spec.Expr) → List Cedar.Spec.Expr
  | [] => []
  | (_, x) :: xs => rescueSubs x ++ rescueSubsPairs xs
end

/-- Every sub-expression of the policies' conditions. -/
def rescuePolicySubs (ps : Cedar.Spec.Policies) : List Cedar.Spec.Expr :=
  ps.foldr (fun p acc => p.condition.foldr (fun c acc2 => rescueSubs c.body ++ acc2) acc) []

def rescueScopeUIDs : Cedar.Spec.Scope → List Cedar.Spec.EntityUID
  | .eq u => [u] | .mem u => [u] | .isMem _ u => [u] | _ => []

/-- The entities a policy names, in its scopes and in its conditions. -/
def rescuePolicyUIDs (p : Cedar.Spec.Policy) : List Cedar.Spec.EntityUID :=
  (match p.principalScope with
   | .principalScope s => rescueScopeUIDs s) ++
  (match p.resourceScope with
   | .resourceScope s => rescueScopeUIDs s) ++
  (match p.actionScope with
   | .actionScope s => rescueScopeUIDs s
   | .actionInAny ls => ls) ++
  (rescuePolicySubs [p]).filterMap fun
    | .lit (.entityUID u) => some u
    | _ => none

/-- S5.2: the schema declares the entity: an action, an entity of a standard type, or a
declared EID of an enumerated type. -/
def rescueDeclaredUID (schema : Cedar.Validation.Schema) (u : Cedar.Spec.EntityUID) : Bool :=
  (rescueMapKeys schema.acts).contains u ||
  (match rescueLookupL schema.ets u.ty with
   | some (.standard _) => true
   | some (.enum eids) => (rescueSetL eids).contains u.eid
   | none => false)

/-- S3, S4: `isAuthorized` on the one policy `p` shows that the policy is satisfied (it is
among the determining policies). -/
def rescueSat (req : Cedar.Spec.Request) (es : Cedar.Spec.Entities) (p : Cedar.Spec.Policy) :
    Bool :=
  !(rescueSetL (Cedar.Spec.isAuthorized req es [p]).determiningPolicies).isEmpty

/-- An entity of type `ety` that the schema declares (S5.2): for a standard type, the one named
`name`; for an enumerated type, one of its declared EIDs; for a type that only actions have, one
of the schema's actions. `none` when the schema declares no entity of this type. -/
def rescueUID (schema : Cedar.Validation.Schema) (ety : Cedar.Spec.EntityType) (name : String)
    (n : Nat) : Option Cedar.Spec.EntityUID :=
  match rescueLookupL schema.ets ety with
  | some (.standard _) => some { ty := ety, eid := name }
  | some (.enum eids) =>
    let l := rescueSetL eids
    l[n % l.length]?.map fun eid => { ty := ety, eid := eid }
  | none =>
    let l := (rescueMapKeys schema.acts).filter (fun a => a.ty == ety)
    l[n % l.length]?

mutual
/-- A value of type `ty` (S5.1), from the string `name` and the number `n`; `none` when the input
gives no value of this type. -/
def rescueVal (schema : Cedar.Validation.Schema) (name : String) (n : Nat) :
    Cedar.Validation.CedarType → Option Cedar.Spec.Value
  | .bool .tt => some (.prim (.bool true))    -- S5.1: the singleton type True
  | .bool .ff => some (.prim (.bool false))   -- S5.1: the singleton type False
  | .bool .anyBool => some (.prim (.bool (n % 2 == 0)))
  | .int => some (.prim (.int (Int64.ofNat n)))
  | .string => some (.prim (.string name))
  | .entity ety => (rescueUID schema ety name n).map fun u => .prim (.entityUID u)
  | .set t =>
    match rescueVal schema name n t with
    | some v => some (.set (.mk [v]))
    | none => some (.set (.mk []))
  | .record (.mk l) => (rescueFields schema n l).map fun fs => .record (.mk fs)
  | .ext .decimal => some (.ext (.decimal (Int64.ofNat n)))
  | .ext .datetime => some (.ext (.datetime { val := Int64.ofNat n }))
  | .ext .duration => some (.ext (.duration { val := Int64.ofNat n }))
  -- S2.11.2 describes ip values only as results of `ip(s)`: none is built here.
  | .ext .ipAddr => none
/-- The fields of a record of the given type: every required attribute, and each optional one
that a value can be built for. `none` when a required attribute has no value. The attributes
stay in the type's order, which is sorted (the domain's schemas are well-formed, S1.2). -/
def rescueFields (schema : Cedar.Validation.Schema) (n : Nat) :
    List (Cedar.Spec.Attr × Cedar.Validation.Qualified Cedar.Validation.CedarType) →
    Option (List (Cedar.Spec.Attr × Cedar.Spec.Value))
  | [] => some []
  | (a, .required t) :: rest => do
    let v ← rescueVal schema a (n + a.length) t
    let vs ← rescueFields schema n rest
    pure ((a, v) :: vs)
  | (a, .optional t) :: rest => do
    let vs ← rescueFields schema n rest
    pure (match rescueVal schema a (n + a.length) t with
          | some v => (a, v) :: vs
          | none => vs)
end

/-- The entity data of `u` under its declared type: its attributes, no ancestors (none is
required), and a tag of the declared tag type for each key of `tagKeys` (sorted, no duplicates).
`none` when a required attribute has no value, or when `u`'s type is not in the entity schema
(`u` is then an action, which `rescueActions` gives). -/
def rescueEntity (schema : Cedar.Validation.Schema) (n : Nat) (tagKeys : List String)
    (u : Cedar.Spec.EntityUID) : Option (Cedar.Spec.EntityUID × Cedar.Spec.EntityData) :=
  match rescueLookupL schema.ets u.ty with
  | some (.standard e) => do
    let attrs ← rescueFields schema n (rescueMapL e.attrs)
    let tags := match e.tags with
      | some t =>
        tagKeys.filterMap fun k => (rescueVal schema k (n + k.length) t).map fun v => (k, v)
      | none => []
    pure (u, { attrs := .mk attrs, ancestors := .mk [], tags := .mk tags })
  | some (.enum _) => some (u, { attrs := .mk [], ancestors := .mk [], tags := .mk [] })
  | none => none

/-- The entities to add to the store for `u` as principal or resource: none for an action (it
is among `rescueActions`), else `u` with its data. `none` when `rescueEntity` gives none. -/
def rescueOwn (schema : Cedar.Validation.Schema) (n : Nat) (tagKeys : List String)
    (u : Cedar.Spec.EntityUID) : Option (List (Cedar.Spec.EntityUID × Cedar.Spec.EntityData)) :=
  if (rescueMapKeys schema.acts).contains u then some []
  else (rescueEntity schema n tagKeys u).map fun x => [x]

/-- Every action of the schema as an entity, with the ancestors the schema gives it. -/
def rescueActions (schema : Cedar.Validation.Schema) :
    List (Cedar.Spec.EntityUID × Cedar.Spec.EntityData) :=
  (rescueMapL schema.acts).map fun (a, e) =>
    (a, { attrs := .mk [], ancestors := e.ancestors, tags := .mk [] })

/-- Insert an entity into a list sorted by UID (S1.2); an entity already there is kept. -/
def rescueInsert (x : Cedar.Spec.EntityUID × Cedar.Spec.EntityData) :
    List (Cedar.Spec.EntityUID × Cedar.Spec.EntityData) →
    List (Cedar.Spec.EntityUID × Cedar.Spec.EntityData)
  | [] => [x]
  | y :: ys =>
    if x.1 == y.1 then y :: ys
    else if decide (x.1 < y.1) then x :: y :: ys
    else y :: rescueInsert x ys

/-- The entities of type `ety` to use as principal or resource: those the policy names that the
schema declares (the first two), and the one `rescueUID` gives for the type's own name. -/
def rescueCandidates (schema : Cedar.Validation.Schema) (p : Cedar.Spec.Policy)
    (ety : Cedar.Spec.EntityType) (n : Nat) : List Cedar.Spec.EntityUID :=
  ((((rescuePolicyUIDs p).filter fun u =>
      u.ty == ety && rescueDeclaredUID schema u).eraseDups).take 2 ++
    (rescueUID schema ety ety.id n).toList).eraseDups

/-- The string literals of the policy, sorted and without duplicates: the tag keys. -/
def rescueTagKeys (p : Cedar.Spec.Policy) : List String :=
  rescueNorm ((rescuePolicySubs [p]).filterMap fun
    | .lit (.string s) => some s
    | _ => none)

/-- The requests and entity stores built for the environment of action `act` (with schema entry
`entry`), principal type `pty` and resource type `rty` (S7 "Environments"). The list is empty
where conforming values cannot be built from the input; each such case is marked below. -/
def rescueCases (schema : Cedar.Validation.Schema) (p : Cedar.Spec.Policy)
    (act : Cedar.Spec.EntityUID) (entry : Cedar.Validation.ActionSchemaEntry)
    (pty rty : Cedar.Spec.EntityType) :
    List (Cedar.Spec.Request × Cedar.Spec.Entities) :=
  let n := p.id.length
  -- Skipped: an action whose type the entity schema also declares. Its entity would have to be
  -- the action (the action schema's ancestors, S7) and an entity of the declared type (that
  -- type's attributes, S5.3) at once.
  if (rescueMapKeys schema.acts).any (fun a => (rescueLookupL schema.ets a.ty).isSome) then [] else
  -- Skipped: a required context attribute with no value (`rescueFields`).
  match rescueFields schema n (rescueMapL entry.context) with
  | none => []
  | some ctx =>
    let keys := rescueTagKeys p
    -- Skipped (no candidate): the schema declares no entity of the principal's or the
    -- resource's type (S5.2), so no request of this environment exists.
    (rescueCandidates schema p pty n).flatMap fun pu =>
      (rescueCandidates schema p rty n).flatMap fun ru =>
        -- Skipped: a required attribute of the principal or the resource with no value.
        match rescueOwn schema n keys pu, rescueOwn schema n keys ru with
        | some a, some b =>
          let es : Cedar.Spec.Entities := .mk ((a ++ b).foldr rescueInsert (rescueActions schema))
          let req : Cedar.Spec.Request :=
            { principal := pu, action := act, resource := ru, context := .mk ctx }
          -- Skipped: a request and store outside the inputs S4 is specified for (S1.2
          -- well-formed sets and maps; S2.5: "Tests should therefore use stores whose ancestor
          -- sets are transitively closed", which fails when the schema's action ancestors are
          -- not closed).
          if BenchDomains.isAuthorizedWellDefined (req, es, [p]) then [(req, es)] else []
        | _, _ => []

/-- S7, S3, S4: a policy that `validate` reports as `.impossiblePolicy` is not satisfied by any
request and entities built from the schema, in any of the schema's environments. -/
def validateImpossibleNeverTrue : BenchInput.Cedar_Validation_validate → Except String Unit
  | (ps, schema) => rescueAllE ps fun p =>
    match Cedar.Validation.validate [p] schema with
    | .error (.impossiblePolicy _) =>
      -- S7 "Environments": each action, with each of its principal and resource types.
      rescueAllE (rescueMapL schema.acts) fun (act, entry) =>
        rescueAllE (rescueSetL entry.appliesToPrincipal) fun pty =>
          rescueAllE (rescueSetL entry.appliesToResource) fun rty =>
            rescueAllE (rescueCases schema p act entry pty rty) fun (req, es) =>
              rescueCheck (!rescueSat req es p) fun _ =>
                s!"validate reports policy {p.id} as impossible, but it is satisfied by request " ++
                s!"{reprStr req} with entities {reprStr es}"
    | _ => .ok ()

end BenchProps
