import BasaltCedar.InputTypes
import BasaltCedar.InputConstraints
import Basalt.Combinators
import Basalt.Gen

namespace BenchGens

/-! ## Size bounds (all stated in `coverage`) -/

/-- Maximum length of an arbitrary string. -/
def strBound : Nat := 6
/-- Maximum length of a list / set / map. -/
def listBound : Nat := 3
/-- Maximum depth of an expression. -/
def exprDepth : Nat := 3
/-- Maximum nesting depth of a value / Cedar type. -/
def nestDepth : Nat := 2
/-- Maximum number of integer-part digits of a decimal string (enough to pass the Int64 range). -/
def decDigitBound : Nat := 16
/-- Maximum number of digits of a duration quantity (enough to pass the Int64 range). -/
def durDigitBound : Nat := 19
/-- Bound on `level`. -/
def levelBound : Nat := 10

/-- `wf`: build well-formed sets/maps and respect C2–C5.
    `safe`: also avoid the inputs C7–C10, which input-structure.md says generators must avoid
    (isAuthorizedWellDefined only). -/
structure Cfg where
  wf : Bool
  safe : Bool

/-! ## Basic helpers -/

def pickList [Gen G] {α : Type} (x : α) (xs : List α) : G α := do
  let i ← chooseNat 0 xs.length
  pure ((x :: xs).getD i x)

def genListN [Gen G] {α : Type} (g : G α) : Nat → G (List α)
  | 0 => pure []
  | k + 1 => do
    let x ← g
    let xs ← genListN g k
    pure (x :: xs)

def genListRange [Gen G] {α : Type} (lo hi : Nat) (g : G α) : G (List α) := do
  let k ← chooseNat 0 (hi - lo)
  genListN g (lo + k)

def genList [Gen G] {α : Type} (g : G α) : G (List α) := genListRange 0 listBound g

def genPair [Gen G] {α β : Type} (ga : G α) (gb : G β) : G (α × β) := do
  let a ← ga
  let b ← gb
  pure (a, b)

def genBool [Gen G] : G Bool := do
  let n ← chooseNat 0 1
  pure (n == 1)

/-- A Unicode scalar value, uniformly. -/
def uniformChar [Gen G] : G Char := do
  let n ← chooseNat 0 (0x10FFFF - 0x800)
  let m := if n < 0xD800 then n else n + 0x800
  pure (Char.ofNat m)

/-- The lexical rung's character classes: ASCII digits, ASCII letters, ASCII punctuation, ASCII
whitespace; `lexChar` adds a fifth, any scalar. -/
def lexClasses : List (List Char) :=
  ["0123456789".toList,
   ((List.range 26).map fun i => Char.ofNat (65 + i)) ++ ((List.range 26).map fun i => Char.ofNat (97 + i)),
   "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~".toList,
   " \t\n\r".toList]

/-- A class uniformly, then a character uniformly within it. -/
def lexChar [Gen G] : G Char := do
  let k ← chooseNat 0 lexClasses.length
  match lexClasses[k]? with
  | some (c :: cs) => pickList c cs
  | _ => uniformChar

/-- The ladder's rung, set for a whole run by `BASALT_CHARSET` (the runner's `…Lex` strategies):
uniform scalars by default, `lexChar` on the lexical rung. -/
initialize charsetLex : Bool ← do return (← IO.getEnv "BASALT_CHARSET") == some "lex"

def genChar [Gen G] : G Char := if charsetLex then lexChar else uniformChar

def genString [Gen G] : G String := do
  let cs ← genListRange 0 strBound genChar
  pure (String.mk cs)

def genInt64 [Gen G] : G Int64 := do
  let i ← chooseInt (-9223372036854775808) 9223372036854775807
  pure (Int64.ofInt i)

/-! ## Sorting into well-formed sets and maps -/

def insertBy {β α : Type} [LT α] [DecidableRel (α := α) (· < ·)] (key : β → α) (x : β) :
    List β → List β
  | [] => [x]
  | h :: t =>
    if key x < key h then x :: h :: t
    else if key h < key x then h :: insertBy key x t
    else h :: t

/-- Sort strictly; on a duplicate key the earlier element is kept. -/
def sortDedup {β α : Type} [LT α] [DecidableRel (α := α) (· < ·)] (key : β → α) (l : List β) :
    List β :=
  l.foldl (fun acc x => insertBy key x acc) []

def mkSet {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] (c : Cfg) (l : List α) :
    Cedar.Data.Set α :=
  if c.wf then .mk (sortDedup id l) else .mk l

def mkMap {α β : Type} [LT α] [DecidableRel (α := α) (· < ·)] (c : Cfg) (l : List (α × β)) :
    Cedar.Data.Map α β :=
  if c.wf then .mk (sortDedup (·.1) l) else .mk l

def dedupKeys {β : Type} (l : List (String × β)) : List (String × β) :=
  l.foldl (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []

/-! ## Names, UIDs -/

def genName [Gen G] : G Cedar.Spec.Name := do
  let i ← genString
  let p ← genList genString
  pure { id := i, path := p }

def genUID [Gen G] : G Cedar.Spec.EntityUID := do
  let t ← genName
  let e ← genString
  pure { ty := t, eid := e }

/-! ## Extension values (F1: decimal, datetime, duration; ip values only via `ip("…")`) -/

def genExt [Gen G] : G Cedar.Spec.Ext :=
  oneOf [fun _ => Cedar.Spec.Ext.decimal <$> genInt64,
         fun _ => do
           let v ← genInt64
           pure (Cedar.Spec.Ext.datetime { val := v }),
         fun _ => do
           let v ← genInt64
           pure (Cedar.Spec.Ext.duration { val := v })]

/-! ## Prims and values -/

def genPrim [Gen G] : G Cedar.Spec.Prim :=
  oneOf [fun _ => Cedar.Spec.Prim.bool <$> genBool,
         fun _ => Cedar.Spec.Prim.int <$> genInt64,
         fun _ => Cedar.Spec.Prim.string <$> genString,
         fun _ => Cedar.Spec.Prim.entityUID <$> genUID]

def genValue [Gen G] (c : Cfg) : Nat → G Cedar.Spec.Value
  | 0 => oneOf [fun _ => Cedar.Spec.Value.prim <$> genPrim,
                fun _ => Cedar.Spec.Value.ext <$> genExt]
  | d + 1 =>
    oneOf [fun _ => Cedar.Spec.Value.prim <$> genPrim,
           fun _ => do
             let l ← genList (genValue c d)
             pure (Cedar.Spec.Value.set (mkSet c l)),
           fun _ => do
             let l ← genList (genPair genString (genValue c d))
             pure (Cedar.Spec.Value.record (mkMap c l)),
           fun _ => Cedar.Spec.Value.ext <$> genExt]

def genValueMap [Gen G] (c : Cfg) : G (Cedar.Data.Map Cedar.Spec.Attr Cedar.Spec.Value) := do
  let l ← genList (genPair genString (genValue c nestDepth))
  pure (mkMap c l)

/-! ## F4 string formats -/

def pad (w n : Nat) : String :=
  let s := toString n
  String.mk (List.replicate (w - s.length) '0') ++ s

def genDigits [Gen G] (lo hi : Nat) : G String := do
  let ds ← genListRange lo hi (do
    let d ← chooseNat 0 9
    pure (Char.ofNat (48 + d)))
  pure (String.mk ds)

def genSign [Gen G] : G String := oneOf [fun _ => pure "", fun _ => pure "-"]

/-- Optional `-`, 1+ digits, `.`, 1 to 4 digits. -/
def genDecimalStr [Gen G] : G String := do
  let s ← genSign
  let a ← genDigits 1 decDigitBound
  let b ← genDigits 1 4
  pure (s ++ a ++ "." ++ b)

def genIPv4 [Gen G] : G String := do
  let os ← genListN (chooseNat 0 255) 4
  pure (".".intercalate (os.map toString))

def genHexGroup [Gen G] : G String := do
  let n ← chooseNat 0 65535
  pure (String.mk (Nat.toDigits 16 n))

def genIPv6 [Gen G] : G String :=
  oneOf [fun _ => do
           let gs ← genListN genHexGroup 8
           pure (":".intercalate gs),
         fun _ => do
           let k ← chooseNat 0 7
           let j ← chooseNat 0 (7 - k)
           let a ← genListN genHexGroup k
           let b ← genListN genHexGroup j
           pure (":".intercalate a ++ "::" ++ ":".intercalate b)]

/-- "An IPv4 or IPv6 address, optionally followed by a CIDR suffix /n". -/
def genIpStr [Gen G] : G String :=
  oneOf [fun _ => do
           let a ← genIPv4
           oneOf [fun _ => pure a, fun _ => do
             let n ← chooseNat 0 32
             pure (a ++ "/" ++ toString n)],
         fun _ => do
           let a ← genIPv6
           oneOf [fun _ => pure a, fun _ => do
             let n ← chooseNat 0 128
             pure (a ++ "/" ++ toString n)]]

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def monthLen (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A datetime string in one of the five forms, fields in their documented ranges.
    `exactDays`: the day never exceeds the month's length (C4). -/
def genDatetimeStr [Gen G] (exactDays : Bool) (minYear : Nat) : G String := do
  let y0 ← chooseNat 0 (9999 - minYear)
  let y := minYear + y0
  let mo ← chooseNat 1 12
  let d0 ← chooseNat 0 ((if exactDays then monthLen y mo else 31) - 1)
  let d := d0 + 1
  let date := pad 4 y ++ "-" ++ pad 2 mo ++ "-" ++ pad 2 d
  let form ← chooseNat 0 4
  let h ← chooseNat 0 23
  let mi ← chooseNat 0 59
  let s ← chooseNat 0 59
  let ms ← chooseNat 0 999
  let sign ← oneOf [fun _ => pure "+", fun _ => pure "-"]
  let oh ← chooseNat 0 23
  let om ← chooseNat 0 59
  let base := date ++ "T" ++ pad 2 h ++ ":" ++ pad 2 mi ++ ":" ++ pad 2 s
  let off := sign ++ pad 2 oh ++ pad 2 om
  pure (match form with
    | 0 => date
    | 1 => base ++ "Z"
    | 2 => base ++ "." ++ pad 3 ms ++ "Z"
    | 3 => base ++ off
    | _ => base ++ "." ++ pad 3 ms ++ off)

/-- Optional `-`, then each of d,h,m,s,ms present or omitted, in order. -/
def genDurationStr [Gen G] (allowNeg : Bool) : G String := do
  let s ← if allowNeg then genSign else pure ""
  let parts ← ["d", "h", "m", "s", "ms"].mapM (fun u =>
    oneOf [fun _ => pure "", fun _ => do
      let q ← genDigits 1 durDigitBound
      pure (q ++ u)])
  pure (s ++ String.join parts)

/-! ## Expressions -/

def genVar [Gen G] : G Cedar.Spec.Var :=
  pickList .principal [.action, .resource, .context]

def genBinaryOp [Gen G] : G Cedar.Spec.BinaryOp :=
  pickList .eq [.mem, .hasTag, .getTag, .less, .lessEq, .add, .sub, .mul, .contains,
    .containsAll, .containsAny]

def genExtFun [Gen G] : G Cedar.Spec.ExtFun :=
  pickList .decimal [.lessThan, .lessThanOrEqual, .greaterThan, .greaterThanOrEqual, .ip,
    .isIpv4, .isIpv6, .isLoopback, .isMulticast, .isInRange, .datetime, .duration, .offset,
    .durationSince, .toDate, .toTime, .toMilliseconds, .toSeconds, .toMinutes, .toHours, .toDays]

def genPattern [Gen G] : G Cedar.Spec.Pattern :=
  genList (oneOf [fun _ => pure Cedar.Spec.PatElem.star,
                  fun _ => Cedar.Spec.PatElem.justChar <$> genChar])

def genUnaryOp [Gen G] : G Cedar.Spec.UnaryOp :=
  oneOf [fun _ => pure .not, fun _ => pure .neg, fun _ => pure .isEmpty,
         fun _ => Cedar.Spec.UnaryOp.like <$> genPattern,
         fun _ => Cedar.Spec.UnaryOp.is <$> genName]

def strLit (s : String) : Cedar.Spec.Expr := .lit (.string s)

def genFormatStr [Gen G] (c : Cfg) (f : Cedar.Spec.ExtFun) : G String :=
  match f with
  | .decimal => genDecimalStr
  | .ip => genIpStr
  | .datetime => genDatetimeStr c.wf 0
  | _ => genDurationStr true

/-- A format string with one edit at a uniform position: a `lexChar` inserted, a character
replaced by one, or a character deleted. The lexical rung's near misses of the F4 formats. -/
def genNearFormatStr [Gen G] (c : Cfg) (f : Cedar.Spec.ExtFun) : G String := do
  let cs := (← genFormatStr c f).toList
  let i ← chooseNat 0 cs.length
  let ch ← lexChar
  let op ← chooseNat 0 2
  pure (String.mk (match op with
    | 0 => cs.take i ++ ch :: cs.drop i
    | 1 => cs.take i ++ ch :: cs.drop (i + 1)
    | _ => cs.take i ++ cs.drop (i + 1)))

/-- A string literal argument of a constructor: half in the F4 format, half any string. On the
lexical rung the any-string half is split with near misses of the format. -/
def genCtorStrLit [Gen G] (c : Cfg) (f : Cedar.Spec.ExtFun) : G Cedar.Spec.Expr :=
  if charsetLex then
    oneOf [fun _ => strLit <$> genFormatStr c f, fun _ => strLit <$> genString,
           fun _ => strLit <$> genNearFormatStr c f]
  else
    oneOf [fun _ => strLit <$> genFormatStr c f, fun _ => strLit <$> genString]

/-- Argument of a constructor (S5.3: a string literal, accepted or not, versus a non-literal
    argument). In `safe` mode a `datetime` argument is always a literal (C8). -/
def genCtorArg [Gen G] (c : Cfg) (f : Cedar.Spec.ExtFun) (sub : G Cedar.Spec.Expr) :
    G Cedar.Spec.Expr :=
  if c.safe && f == .datetime then genCtorStrLit c f
  else oneOf [fun _ => genCtorStrLit c f, fun _ => sub]

/-- A call with the documented number of arguments (C3). -/
def genCallArity [Gen G] (c : Cfg) (f : Cedar.Spec.ExtFun) (sub : G Cedar.Spec.Expr) :
    G Cedar.Spec.Expr :=
  match f with
  | .decimal | .ip | .datetime | .duration => do
    let a ← genCtorArg c f sub
    pure (.call f [a])
  | .toDate | .toTime =>
    if c.safe then do
      -- C9: the receiver must not be before 1970; a year ≥ 1971 stays after 1970 under
      -- any UTC offset (< 24h).
      let s ← genDatetimeStr true 1971
      pure (.call f [.call .datetime [strLit s]])
    else do
      let a ← sub
      pure (.call f [a])
  | .toMilliseconds | .toSeconds | .toMinutes | .toHours | .toDays =>
    if c.safe then do
      -- C10: the receiver must not be a negative duration.
      let s ← genDurationStr false
      pure (.call f [.call .duration [strLit s]])
    else do
      let a ← sub
      pure (.call f [a])
  | .isInRange => do
    let args ← genListRange 1 listBound sub
    pure (.call f args)
  | .lessThan | .lessThanOrEqual | .greaterThan | .greaterThanOrEqual
  | .offset | .durationSince => do
    let a ← sub
    let b ← sub
    pure (.call f [a, b])
  | _ => do
    let a ← sub
    pure (.call f [a])

def genCall [Gen G] (c : Cfg) (sub : G Cedar.Spec.Expr) : G Cedar.Spec.Expr := do
  let f ← genExtFun
  if c.wf then genCallArity c f sub
  else do
    let args ← genList sub
    pure (.call f args)

def genExpr [Gen G] (c : Cfg) : Nat → G Cedar.Spec.Expr
  | 0 => oneOf [fun _ => Cedar.Spec.Expr.lit <$> genPrim,
                fun _ => Cedar.Spec.Expr.var <$> genVar]
  | d + 1 =>
    let sub := genExpr c d
    oneOf [
      fun _ => Cedar.Spec.Expr.lit <$> genPrim,
      fun _ => Cedar.Spec.Expr.var <$> genVar,
      fun _ => do
        let a ← sub
        let b ← sub
        let e ← sub
        pure (.ite a b e),
      fun _ => do
        let a ← sub
        let b ← sub
        pure (.and a b),
      fun _ => do
        let a ← sub
        let b ← sub
        pure (.or a b),
      fun _ => do
        let op ← genUnaryOp
        let a ← sub
        pure (.unaryApp op a),
      fun _ => do
        let op ← genBinaryOp
        let a ← sub
        let b ← sub
        pure (.binaryApp op a b),
      fun _ => do
        let a ← sub
        let n ← genString
        pure (.getAttr a n),
      fun _ => do
        let a ← sub
        let n ← genString
        pure (.hasAttr a n),
      fun _ => do
        let a ← sub
        let n ← genString
        -- C7 (safe mode): no intermediate value, so the chain is a single attribute.
        let ns ← if c.safe then pure [] else genList genString
        pure (.extHasAttr a n ns),
      fun _ => do
        let l ← genList sub
        pure (.set l),
      fun _ => do
        let l ← genList (genPair genString sub)
        pure (.record (if c.wf then dedupKeys l else l)),
      fun _ => genCall c sub]

/-! ## Policies -/

def genScope [Gen G] : G Cedar.Spec.Scope :=
  oneOf [fun _ => pure .any,
         fun _ => Cedar.Spec.Scope.eq <$> genUID,
         fun _ => Cedar.Spec.Scope.mem <$> genUID,
         fun _ => Cedar.Spec.Scope.is <$> genName,
         fun _ => do
           let t ← genName
           let u ← genUID
           pure (.isMem t u)]

def genPolicy [Gen G] (c : Cfg) : G Cedar.Spec.Policy := do
  let pid ← genString
  let eff ← pickList Cedar.Spec.Effect.permit [.forbid]
  let p ← genScope
  let a ← oneOf [fun _ => Cedar.Spec.ActionScope.actionScope <$> genScope,
                 fun _ => Cedar.Spec.ActionScope.actionInAny <$> genList genUID]
  let r ← genScope
  let conds ← genList (do
    let k ← pickList Cedar.Spec.ConditionKind.when [.unless]
    let b ← genExpr c exprDepth
    pure ({ kind := k, body := b } : Cedar.Spec.Condition))
  pure { id := pid, effect := eff, principalScope := .principalScope p, actionScope := a,
         resourceScope := .resourceScope r, condition := conds }

/-! ## isAuthorized -/

def closeAnc (l : List (Cedar.Spec.EntityUID × List Cedar.Spec.EntityUID)) :
    Nat → List (Cedar.Spec.EntityUID × List Cedar.Spec.EntityUID)
  | 0 => l
  | n + 1 =>
    closeAnc (l.map fun (u, anc) =>
      (u, sortDedup id (anc ++ anc.flatMap fun a =>
        match l.find? (fun q => q.1 == a) with
        | some q => q.2
        | none => []))) n

def genAuthWith [Gen G] (c : Cfg) : G BenchInput.Cedar_Spec_isAuthorized := do
  let ps ← genList (genPolicy c)
  let p ← genUID
  let a ← genUID
  let r ← genUID
  let ctx ← genValueMap c
  let ents ← genList (do
    let u ← genUID
    let anc ← genList genUID
    let am ← genValueMap c
    let tg ← genValueMap c
    pure (u, anc, am, tg))
  let es : Cedar.Spec.Entities :=
    if c.wf then
      let sorted := sortDedup (·.1) ents
      let closed := closeAnc (sorted.map fun (u, anc, _, _) => (u, anc)) sorted.length
      .mk (sorted.zipWith (fun (u, _, am, tg) (_, anc) =>
        (u, ({ attrs := am, ancestors := .mk anc, tags := tg } : Cedar.Spec.EntityData))) closed)
    else
      .mk (ents.map fun (u, anc, am, tg) =>
        (u, ({ attrs := am, ancestors := .mk anc, tags := tg } : Cedar.Spec.EntityData)))
  pure ({ principal := p, action := a, resource := r, context := ctx }, es, ps)

/-! ## Schemas -/

def genBoolType [Gen G] : G Cedar.Validation.BoolType := pickList .anyBool [.tt, .ff]

def genExtType [Gen G] : G Cedar.Validation.ExtType :=
  pickList .ipAddr [.decimal, .datetime, .duration]

def genQualified [Gen G] {α : Type} (g : G α) : G (Cedar.Validation.Qualified α) :=
  oneOf [fun _ => Cedar.Validation.Qualified.optional <$> g,
         fun _ => Cedar.Validation.Qualified.required <$> g]

def genCedarType [Gen G] (c : Cfg) : Nat → G Cedar.Validation.CedarType
  | 0 => oneOf [fun _ => Cedar.Validation.CedarType.bool <$> genBoolType,
                fun _ => pure .int, fun _ => pure .string,
                fun _ => Cedar.Validation.CedarType.entity <$> genName,
                fun _ => Cedar.Validation.CedarType.ext <$> genExtType]
  | d + 1 =>
    oneOf [fun _ => Cedar.Validation.CedarType.bool <$> genBoolType,
           fun _ => pure .int, fun _ => pure .string,
           fun _ => Cedar.Validation.CedarType.entity <$> genName,
           fun _ => Cedar.Validation.CedarType.set <$> genCedarType c d,
           fun _ => do
             let l ← genList (genPair genString (genQualified (genCedarType c d)))
             pure (.record (mkMap c l)),
           fun _ => Cedar.Validation.CedarType.ext <$> genExtType]

def genRecordType [Gen G] (c : Cfg) : G Cedar.Validation.RecordType := do
  let l ← genList (genPair genString (genQualified (genCedarType c nestDepth)))
  pure (mkMap c l)

def genEntitySchemaEntry [Gen G] (c : Cfg) : G Cedar.Validation.EntitySchemaEntry :=
  oneOf [fun _ => do
           let anc ← genList genName
           let am ← genRecordType c
           let tg ← oneOf [fun _ => pure none,
                           fun _ => some <$> genCedarType c nestDepth]
           pure (.standard { ancestors := mkSet c anc, attrs := am, tags := tg }),
         fun _ => do
           let l ← genList genString
           pure (.enum (mkSet c l))]

def genActionEntry [Gen G] (c : Cfg) (nonEmpty : Bool) :
    G Cedar.Validation.ActionSchemaEntry := do
  let lo := if nonEmpty then 1 else 0
  let ps ← genListRange lo listBound genName
  let rs ← genListRange lo listBound genName
  let anc ← genList genUID
  let ctx ← genRecordType c
  pure { appliesToPrincipal := mkSet c ps, appliesToResource := mkSet c rs,
         ancestors := mkSet c anc, context := ctx }

def genValidateWith [Gen G] (c : Cfg) : G (Cedar.Spec.Policies × Cedar.Validation.Schema) := do
  let k ← chooseNat 0 listBound
  let ps ← genListN (genPolicy c) k
  let etsL ← genList (genPair genName (genEntitySchemaEntry c))
  let actsL ←
    if c.wf && k > 0 then do
      -- C11: some action has non-empty appliesToPrincipal and appliesToResource.
      let a ← genUID
      let e ← genActionEntry c true
      let rest ← genListRange 0 (listBound - 1) (genPair genUID (genActionEntry c false))
      pure ((a, e) :: rest)
    else genList (genPair genUID (genActionEntry c false))
  pure (ps, { ets := mkMap c etsL, acts := mkMap c actsL })

/-! ## The generators -/

def isAuthorizedAny [Gen G] : G BenchInput.Cedar_Spec_isAuthorized :=
  genAuthWith { wf := false, safe := false }

def isAuthorizedWellDefined [Gen G] : G BenchInput.Cedar_Spec_isAuthorized :=
  genAuthWith { wf := true, safe := true }

def validateAny [Gen G] : G BenchInput.Cedar_Validation_validate :=
  genValidateWith { wf := false, safe := false }

def validateWellDefined [Gen G] : G BenchInput.Cedar_Validation_validate :=
  genValidateWith { wf := true, safe := false }

def validateWithLevelAny [Gen G] : G BenchInput.Cedar_Validation_validateWithLevel := do
  let l ← chooseNat 0 levelBound
  let (ps, s) ← genValidateWith { wf := false, safe := false }
  pure (ps, s, l)

def validateWithLevelWellDefined [Gen G] : G BenchInput.Cedar_Validation_validateWithLevel := do
  let l ← chooseNat 0 levelBound
  let (ps, s) ← genValidateWith { wf := true, safe := false }
  pure (ps, s, l)

end BenchGens
