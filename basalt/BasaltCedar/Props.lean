import BasaltCedar.InputTypes
import BasaltCedar.InputConstraints

namespace BenchProps

abbrev Val := Cedar.Spec.Value
abbrev Ex := Cedar.Spec.Expr
abbrev UID := Cedar.Spec.EntityUID
abbrev Ents := Cedar.Spec.Entities
abbrev CT := Cedar.Validation.CedarType

def setL {α : Type} : Cedar.Data.Set α → List α
  | .mk l => l

def mapL {α β : Type} : Cedar.Data.Map α β → List (α × β)
  | .mk l => l

def lookup {α β : Type} [BEq α] (m : Cedar.Data.Map α β) (k : α) : Option β :=
  ((mapL m).find? (fun p => p.1 == k)).map (·.2)

/-! ## Numbers (S2.4) -/

def maxI : Int := 9223372036854775807
def minI : Int := -9223372036854775808
def inRange (i : Int) : Bool := decide (minI ≤ i) && decide (i ≤ maxI)

/-! ## Model evaluator (S2). `none` = the model does not decide this case. -/

abbrev R := Option (Except Unit Val)
def rOk (v : Val) : R := some (.ok v)
def rErr : R := some (.error ())
def rBind (r : R) (f : Val → R) : R :=
  match r with
  | none => none
  | some (.error _) => some (.error ())
  | some (.ok v) => f v
def vBool (b : Bool) : Val := .prim (.bool b)
def vInt (i : Int) : R := if inRange i then rOk (.prim (.int (Int64.ofInt i))) else rErr

/-- Insert into a sorted duplicate-free list (S1.2 `Set.make`). -/
def insV (v : Val) : List Val → List Val
  | [] => [v]
  | x :: xs => if v = x then x :: xs else if v < x then v :: x :: xs else x :: insV v xs

def mkSet (l : List Val) : Val := .set (.mk (l.foldl (fun acc v => insV v acc) []))

def insKV {β : Type} (kv : String × β) : List (String × β) → Option (List (String × β))
  | [] => some [kv]
  | x :: xs =>
    if kv.1 = x.1 then none
    else if kv.1 < x.1 then some (kv :: x :: xs)
    else (insKV kv xs).map (x :: ·)

def mkSortedMap {β : Type} (l : List (String × β)) : Option (List (String × β)) :=
  l.foldlM (fun acc kv => insKV kv acc) []

def inE (es : Ents) (u1 u2 : UID) : Bool :=
  u1 == u2 || (match lookup es u1 with
    | some d => (setL d.ancestors).contains u2
    | none => false)

def likeMatch (p : Cedar.Spec.Pattern) (s : String) : Bool :=
  let cs := s.toList
  let n := cs.length
  let step (reach : List Nat) (pe : Cedar.Spec.PatElem) : List Nat :=
    match pe with
    | .star =>
      match reach.min? with
      | none => []
      | some m => (List.range (n + 1)).filter (fun i => decide (m ≤ i))
    | .justChar c => (reach.filter (fun i => cs[i]? == some c)).map (· + 1)
  (p.foldl step [0]).contains n

/-! ## Extension string formats (S2.11) -/

inductive PR where
  | ok (v : Int)
  | bad
  | unk

def digitsVal (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0
def allDigits (l : List Char) : Bool := l.all Char.isDigit

def parseDecimal (s : String) : Option Int :=
  let cs := s.toList
  let (neg, rest) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let ip := rest.takeWhile Char.isDigit
  let after := rest.dropWhile Char.isDigit
  match after with
  | '.' :: fr =>
    if ip.isEmpty || fr.isEmpty || decide (fr.length > 4) || !allDigits fr then none
    else
      let v : Int := (digitsVal ip : Int) * 10000 + (digitsVal fr : Int) * ((10 ^ (4 - fr.length) : Nat) : Int)
      let v := if neg then -v else v
      if inRange v then some v else none
  | _ => none

def unitOf (r : List Char) : Option (Nat × Nat × List Char) :=
  match r with
  | 'm' :: 's' :: t => some (4, 1, t)
  | 'd' :: t => some (0, 86400000, t)
  | 'h' :: t => some (1, 3600000, t)
  | 'm' :: t => some (2, 60000, t)
  | 's' :: t => some (3, 1000, t)
  | _ => none

def parseDurBody : Nat → List Char → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, cs, minRank =>
    let q := cs.takeWhile Char.isDigit
    let r := cs.dropWhile Char.isDigit
    if q.isEmpty then none else
    match unitOf r with
    | none => none
    | some (rank, mult, t) =>
      if rank < minRank then none else
      let v := digitsVal q * mult
      if t.isEmpty then some v else (parseDurBody fuel t (rank + 1)).map (v + ·)

def parseDuration (s : String) : PR :=
  let cs := s.toList
  let (neg, body) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  -- An empty body is not settled by S2.11.4: leave it.
  if body.isEmpty then .unk else
  match parseDurBody (body.length + 1) body 0 with
  | none => .bad
  | some total =>
    let t : Int := total
    if neg then
      if t > 9223372036854775808 then .bad
      else if t = 9223372036854775808 then .unk
      else .ok (-t)
    else if t > maxI then .bad else .ok t

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
def monthLen (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

def daysFromCivil (y m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then (y : Int) - 1 else y
  let y'' := y' + 400
  let era := y'' / 400
  let yoe := y'' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468 - 146097

def parseTz (tz : List Char) : Option Int :=
  match tz with
  | ['Z'] => some 0
  | [sg, a, b, c, d] =>
    if (sg == '+' || sg == '-') && allDigits [a, b, c, d] then
      let oh := digitsVal [a, b]
      let om := digitsVal [c, d]
      if oh ≤ 23 && om ≤ 59 then
        let off : Int := (oh * 3600000 + om * 60000 : Nat)
        some (if sg == '+' then off else -off)
      else none
    else none
  | _ => none

def parseDatetime (s : String) : PR :=
  match s.toList with
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: e1 :: e2 :: rest =>
    if !allDigits [y1, y2, y3, y4, m1, m2, e1, e2] then .bad else
    let y := digitsVal [y1, y2, y3, y4]
    let mo := digitsVal [m1, m2]
    let d := digitsVal [e1, e2]
    if mo < 1 || mo > 12 || d < 1 || d > 31 then .bad else
    -- S2.11.3: a day beyond its month is unspecified.
    if d > monthLen y mo then .unk else
    let base : Int := daysFromCivil y mo d * 86400000
    match rest with
    | [] => .ok base
    | 'T' :: h1 :: h2 :: ':' :: i1 :: i2 :: ':' :: s1 :: s2 :: tz =>
      if !allDigits [h1, h2, i1, i2, s1, s2] then .bad else
      let h := digitsVal [h1, h2]
      let mi := digitsVal [i1, i2]
      let sec := digitsVal [s1, s2]
      if h > 23 || mi > 59 || sec > 59 then .bad else
      let (ms, tz') : Option Nat × List Char := match tz with
        | '.' :: a :: b :: c :: t => if allDigits [a, b, c] then (some (digitsVal [a, b, c]), t) else (none, t)
        | '.' :: t => (none, t)
        | t => (some 0, t)
      match ms with
      | none => .bad
      | some ms =>
        match parseTz tz' with
        | none => .bad
        | some off =>
          .ok (base + ((h * 3600000 + mi * 60000 + sec * 1000 + ms : Nat) : Int) - off)
    | _ => .bad
  | _ => .bad

/-! ## ip strings (S2.11.2) -/

structure IPv where
  v6 : Bool
  addr : Nat
  pre : Nat

inductive IPR where
  | ok (ip : IPv)
  | bad
  | unk

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- One IPv6 group: `some (some v)` valid, `some none` not settled (upper-case hex), `none` invalid. -/
def hexGroup (s : String) : Option (Option Nat) :=
  let cs := s.toList
  if cs.isEmpty || cs.length > 4 then none
  else if cs.any (fun c => 'A' ≤ c && c ≤ 'F') then
    -- S2.11.2 does not say whether upper-case hex digits are accepted.
    (if cs.all (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')) then some none else none)
  else
    match cs.mapM hexVal with
    | some ds => some (some (ds.foldl (fun a d => a * 16 + d) 0))
    | none => none

def groupsVal (gs : List String) : IPR :=
  let rec go : List String → Nat → IPR
    | [], acc => .ok ⟨true, acc, 0⟩
    | g :: rest, acc =>
      match hexGroup g with
      | none => .bad
      | some none => .unk
      | some (some v) => go rest (acc * 65536 + v)
  go gs 0

def parseV6 (s : String) : IPR :=
  -- S2.11.2 does not describe IPv6 addresses with an embedded IPv4 part.
  if s.toList.contains '.' then .unk else
  match s.splitOn "::" with
  | [whole] =>
    let gs := whole.splitOn ":"
    if gs.length != 8 then .bad else groupsVal gs
  | [l, r] =>
    let gl := if l.isEmpty then [] else l.splitOn ":"
    let gr := if r.isEmpty then [] else r.splitOn ":"
    let n := gl.length + gr.length
    -- `::` standing for no group at all is not settled by S2.11.2.
    if n ≥ 8 then .unk else
    match groupsVal gl, groupsVal gr with
    | .ok a, .ok b => .ok ⟨true, (a.addr * 65536 ^ (8 - gl.length)) + b.addr, 0⟩
    | .bad, _ => .bad
    | _, .bad => .bad
    | _, _ => .unk
  | _ => .bad

def parseV4 (s : String) : IPR :=
  let parts := s.splitOn "."
  if parts.length != 4 then .bad else
  if parts.any (fun p => p.isEmpty || p.length > 3 || !allDigits p.toList) then .bad else
  let vs := parts.map (fun p => digitsVal p.toList)
  if vs.any (fun v => v > 255) then .bad else
  -- S2.11.2 does not say whether octets with leading zeros are accepted.
  if parts.any (fun p => p.length > 1 && p.startsWith "0") then .unk else
  .ok ⟨false, vs.foldl (fun a v => a * 256 + v) 0, 0⟩

def parseIP (s : String) : IPR :=
  let withPre (a : String) (pre : Option String) : IPR :=
    let isV6 := a.toList.contains ':'
    let w := if isV6 then 128 else 32
    let base := if isV6 then parseV6 a else parseV4 a
    match base with
    | .ok ip =>
      match pre with
      | none => .ok { ip with pre := w }
      | some p =>
        if p.isEmpty || !allDigits p.toList then .bad
        else if digitsVal p.toList > w then .bad
        -- S2.11.2 does not say whether a prefix with leading zeros is accepted.
        else if p.length > 1 && p.startsWith "0" then .unk
        else .ok { ip with pre := digitsVal p.toList }
    | r => r
  match s.splitOn "/" with
  | [a] => withPre a none
  | [a, p] => withPre a (some p)
  | _ => .bad

def ipWidth (ip : IPv) : Nat := if ip.v6 then 128 else 32

/-- The receiver's range lies completely within `r` (S2.11.2 `isInRange`). -/
def ipWithin (x r : IPv) : Bool :=
  x.v6 == r.v6 && r.pre ≤ x.pre &&
    x.addr / 2 ^ (ipWidth r - r.pre) == r.addr / 2 ^ (ipWidth r - r.pre)

def isIpV : Val → Bool
  | .ext (.ipaddr _) => true
  | _ => false

def dtV (i : Int) : R := if inRange i then rOk (.ext (.datetime ⟨Int64.ofInt i⟩)) else rErr
def durV (i : Int) : R := if inRange i then rOk (.ext (.duration ⟨Int64.ofInt i⟩)) else rErr

def durConv (d : Cedar.Spec.Duration) (unit : Int) : R :=
  -- S2.11.4: rounding for negative durations is unspecified.
  if d.val.toInt < 0 then none else vInt (d.val.toInt / unit)

def evCall (f : Cedar.Spec.ExtFun) (vs : List Val) : R :=
  match f, vs with
  | .decimal, [.prim (.string s)] =>
    match parseDecimal s with
    | some v => rOk (.ext (.decimal (Int64.ofInt v)))
    | none => rErr
  | .decimal, [_] => rErr
  | .lessThan, [.ext (.decimal a), .ext (.decimal b)] => rOk (vBool (decide (a.toInt < b.toInt)))
  | .lessThan, [_, _] => rErr
  | .lessThanOrEqual, [.ext (.decimal a), .ext (.decimal b)] => rOk (vBool (decide (a.toInt ≤ b.toInt)))
  | .lessThanOrEqual, [_, _] => rErr
  | .greaterThan, [.ext (.decimal a), .ext (.decimal b)] => rOk (vBool (decide (a.toInt > b.toInt)))
  | .greaterThan, [_, _] => rErr
  | .greaterThanOrEqual, [.ext (.decimal a), .ext (.decimal b)] => rOk (vBool (decide (a.toInt ≥ b.toInt)))
  | .greaterThanOrEqual, [_, _] => rErr
  | .ip, [.prim (.string s)] =>
    match parseIP s with
    | .bad => rErr
    -- F1: spec.md gives no field layout for ip values, so a valid one cannot be built here;
    -- the predicates on `ip(..)` calls are checked in `ev` (evIpArgs).
    | _ => none
  | .ip, [_] => rErr
  -- ip values given directly (from the request or entities) have no layout in spec.md (F1).
  | .isIpv4, [v] => if isIpV v then none else rErr
  | .isIpv6, [v] => if isIpV v then none else rErr
  -- S2.11.2 gives isLoopback/isMulticast only by examples.
  | .isLoopback, [v] => if isIpV v then none else rErr
  | .isMulticast, [v] => if isIpV v then none else rErr
  | .isInRange, args =>
    if args.all isIpV then (if args.length ≤ 1 then rErr else none) else rErr
  | .datetime, [.prim (.string s)] =>
    match parseDatetime s with
    | .ok v => dtV v
    | .bad => rErr
    | .unk => none
  | .datetime, [_] => rErr
  | .duration, [.prim (.string s)] =>
    match parseDuration s with
    | .ok v => durV v
    | .bad => rErr
    | .unk => none
  | .duration, [_] => rErr
  | .offset, [.ext (.datetime a), .ext (.duration b)] => dtV (a.val.toInt + b.val.toInt)
  | .offset, [_, _] => rErr
  | .durationSince, [.ext (.datetime a), .ext (.datetime b)] => durV (a.val.toInt - b.val.toInt)
  | .durationSince, [_, _] => rErr
  | .toDate, [.ext (.datetime a)] =>
    -- S2.11.3: unspecified before 1970.
    if a.val.toInt < 0 then none else dtV ((a.val.toInt / 86400000) * 86400000)
  | .toDate, [_] => rErr
  | .toTime, [.ext (.datetime a)] =>
    if a.val.toInt < 0 then none else durV (a.val.toInt % 86400000)
  | .toTime, [_] => rErr
  | .toMilliseconds, [.ext (.duration d)] => durConv d 1
  | .toMilliseconds, [_] => rErr
  | .toSeconds, [.ext (.duration d)] => durConv d 1000
  | .toSeconds, [_] => rErr
  | .toMinutes, [.ext (.duration d)] => durConv d 60000
  | .toMinutes, [_] => rErr
  | .toHours, [.ext (.duration d)] => durConv d 3600000
  | .toHours, [_] => rErr
  | .toDays, [.ext (.duration d)] => durConv d 86400000
  | .toDays, [_] => rErr
  -- S2.11: other arities are unspecified.
  | _, _ => none

def isEntV : Val → Bool
  | .prim (.entityUID _) => true
  | _ => false

def evBin (es : Ents) (op : Cedar.Spec.BinaryOp) (a b : Val) : R :=
  match op, a, b with
  | .eq, _, _ => rOk (vBool (decide (a = b)))
  | .mem, .prim (.entityUID u1), .prim (.entityUID u2) => rOk (vBool (inE es u1 u2))
  | .mem, .prim (.entityUID u1), .set s =>
    let l := setL s
    if l.all isEntV then
      rOk (vBool (l.any (fun v => match v with
        | .prim (.entityUID u2) => inE es u1 u2
        | _ => false)))
    else rErr
  | .mem, _, _ => rErr
  | .hasTag, .prim (.entityUID u), .prim (.string t) =>
    match lookup es u with
    | none => rOk (vBool false)
    | some d => rOk (vBool (lookup d.tags t).isSome)
  | .hasTag, _, _ => rErr
  | .getTag, .prim (.entityUID u), .prim (.string t) =>
    match lookup es u with
    | none => rErr
    | some d =>
      match lookup d.tags t with
      | some v => rOk v
      | none => rErr
  | .getTag, _, _ => rErr
  | .less, .prim (.int x), .prim (.int y) => rOk (vBool (decide (x.toInt < y.toInt)))
  | .less, .ext (.datetime x), .ext (.datetime y) => rOk (vBool (decide (x.val.toInt < y.val.toInt)))
  | .less, .ext (.duration x), .ext (.duration y) => rOk (vBool (decide (x.val.toInt < y.val.toInt)))
  | .less, _, _ => rErr
  | .lessEq, .prim (.int x), .prim (.int y) => rOk (vBool (decide (x.toInt ≤ y.toInt)))
  | .lessEq, .ext (.datetime x), .ext (.datetime y) => rOk (vBool (decide (x.val.toInt ≤ y.val.toInt)))
  | .lessEq, .ext (.duration x), .ext (.duration y) => rOk (vBool (decide (x.val.toInt ≤ y.val.toInt)))
  | .lessEq, _, _ => rErr
  | .add, .prim (.int x), .prim (.int y) => vInt (x.toInt + y.toInt)
  | .add, _, _ => rErr
  | .sub, .prim (.int x), .prim (.int y) => vInt (x.toInt - y.toInt)
  | .sub, _, _ => rErr
  | .mul, .prim (.int x), .prim (.int y) => vInt (x.toInt * y.toInt)
  | .mul, _, _ => rErr
  | .contains, .set s, v => rOk (vBool ((setL s).contains v))
  | .contains, _, _ => rErr
  | .containsAll, .set s1, .set s2 => rOk (vBool ((setL s2).all (fun v => (setL s1).contains v)))
  | .containsAll, _, _ => rErr
  | .containsAny, .set s1, .set s2 => rOk (vBool ((setL s2).any (fun v => (setL s1).contains v)))
  | .containsAny, _, _ => rErr

def evUn (op : Cedar.Spec.UnaryOp) (v : Val) : R :=
  match op, v with
  | .not, .prim (.bool b) => rOk (vBool !b)
  | .not, _ => rErr
  | .neg, .prim (.int i) => vInt (- i.toInt)
  | .neg, _ => rErr
  | .isEmpty, .set s => rOk (vBool (setL s).isEmpty)
  | .isEmpty, _ => rErr
  | .like p, .prim (.string s) => rOk (vBool (likeMatch p s))
  | .like _, _ => rErr
  | .is ety, .prim (.entityUID u) => rOk (vBool (u.ty == ety))
  | .is _, _ => rErr

def evGet (es : Ents) (v : Val) (a : String) : R :=
  match v with
  | .record m =>
    match lookup m a with
    | some x => rOk x
    | none => rErr
  | .prim (.entityUID u) =>
    match lookup es u with
    | none => rErr
    | some d =>
      match lookup d.attrs a with
      | some x => rOk x
      | none => rErr
  | _ => rErr

def evHas (es : Ents) (v : Val) (a : String) : R :=
  match v with
  | .record m => rOk (vBool (lookup m a).isSome)
  | .prim (.entityUID u) =>
    match lookup es u with
    | none => rOk (vBool false)
    | some d => rOk (vBool (lookup d.attrs a).isSome)
  | _ => rErr

def hasPath (es : Ents) : Val → List String → R
  | _, [] => rOk (vBool true)
  | .record m, a :: rest =>
    match lookup m a with
    | none => rOk (vBool false)
    | some v => hasPath es v rest
  | .prim (.entityUID u), a :: rest =>
    match lookup es u with
    | none => rOk (vBool false)
    | some d =>
      match lookup d.attrs a with
      | none => rOk (vBool false)
      | some v => hasPath es v rest
  -- S2.6: unspecified when a value on the path is neither a record nor an entity.
  | _, _ :: _ => none

mutual
def ev (req : Cedar.Spec.Request) (es : Ents) : Ex → R
  | .lit p => rOk (.prim p)
  | .var .principal => rOk (.prim (.entityUID req.principal))
  | .var .action => rOk (.prim (.entityUID req.action))
  | .var .resource => rOk (.prim (.entityUID req.resource))
  | .var .context => rOk (.record req.context)
  | .ite c t e => rBind (ev req es c) fun v =>
    match v with
    | .prim (.bool true) => ev req es t
    | .prim (.bool false) => ev req es e
    | _ => rErr
  | .and a b => rBind (ev req es a) fun v =>
    match v with
    | .prim (.bool false) => rOk (vBool false)
    | .prim (.bool true) => rBind (ev req es b) fun w =>
      match w with
      | .prim (.bool x) => rOk (vBool x)
      | _ => rErr
    | _ => rErr
  | .or a b => rBind (ev req es a) fun v =>
    match v with
    | .prim (.bool true) => rOk (vBool true)
    | .prim (.bool false) => rBind (ev req es b) fun w =>
      match w with
      | .prim (.bool x) => rOk (vBool x)
      | _ => rErr
    | _ => rErr
  | .unaryApp op x => rBind (ev req es x) (evUn op)
  | .binaryApp op a b => rBind (ev req es a) fun va => rBind (ev req es b) fun vb => evBin es op va vb
  | .getAttr x a => rBind (ev req es x) fun v => evGet es v a
  | .hasAttr x a => rBind (ev req es x) fun v => evHas es v a
  | .extHasAttr x a as => rBind (ev req es x) fun v => hasPath es v (a :: as)
  | .set ls =>
    match evL req es ls with
    | none => none
    | some (.error _) => rErr
    | some (.ok vs) => rOk (mkSet vs)
  | .record m =>
    match evP req es m with
    | none => none
    | some (.error _) => rErr
    | some (.ok kvs) =>
      match mkSortedMap kvs with
      | none => none -- S2.10: repeated attribute is unspecified
      | some l => rOk (.record (.mk l))
  | .call f args =>
    let ipFn := match f with
      | .isIpv4 | .isIpv6 | .isInRange => true
      | _ => false
    match (if ipFn then evIpArgs req es args else none) with
    | some (some (.ok ips)) =>
      match f, ips with
      | .isIpv4, [x] => rOk (vBool !x.v6)
      | .isIpv6, [x] => rOk (vBool x.v6)
      | .isInRange, [_] => rErr
      | .isInRange, x :: rs => rOk (vBool (rs.any (fun r => ipWithin x r)))
      | _, _ => none -- S2.11: other arities are unspecified
    | some (some (.error _)) => rErr
    | some none => none
    | none =>
      match evL req es args with
      | none => none
      | some (.error _) => rErr
      | some (.ok vs) => evCall f vs
/-- Arguments that are all `ip(e)` calls: `none` when they are not all of that form,
`some none` when the model does not decide them. -/
def evIpArgs (req : Cedar.Spec.Request) (es : Ents) : List Ex → Option (Option (Except Unit (List IPv)))
  | [] => some (some (.ok []))
  | .call .ip [e] :: rest =>
    match ev req es e with
    | none => some none
    | some (.error _) => some (some (.error ()))
    | some (.ok (.prim (.string s))) =>
      match parseIP s with
      | .bad => some (some (.error ()))
      | .unk => some none
      | .ok ip =>
        match evIpArgs req es rest with
        | some (some (.ok ips)) => some (some (.ok (ip :: ips)))
        | other => other
    | some (.ok _) => some (some (.error ()))
  | _ :: _ => none
def evL (req : Cedar.Spec.Request) (es : Ents) : List Ex → Option (Except Unit (List Val))
  | [] => some (.ok [])
  | x :: xs =>
    match ev req es x with
    | none => none
    | some (.error _) => some (.error ())
    | some (.ok v) =>
      match evL req es xs with
      | none => none
      | some (.error _) => some (.error ())
      | some (.ok vs) => some (.ok (v :: vs))
def evP (req : Cedar.Spec.Request) (es : Ents) : List (String × Ex) → Option (Except Unit (List (String × Val)))
  | [] => some (.ok [])
  | (a, x) :: xs =>
    match ev req es x with
    | none => none
    | some (.error _) => some (.error ())
    | some (.ok v) =>
      match evP req es xs with
      | none => none
      | some (.error _) => some (.error ())
      | some (.ok vs) => some (.ok ((a, v) :: vs))
end

/-! ## Policy satisfaction model (S3) -/

inductive Out where
  | sat | nsat | err | unk
  deriving DecidableEq

def scopeOK (es : Ents) (u : UID) : Cedar.Spec.Scope → Bool
  | .any => true
  | .eq x => u == x
  | .mem x => inE es u x
  | .is ety => u.ty == ety
  | .isMem ety x => u.ty == ety && inE es u x

def condsOut (req : Cedar.Spec.Request) (es : Ents) : List Cedar.Spec.Condition → Out
  | [] => .sat
  | c :: cs =>
    match ev req es c.body with
    | none => .unk
    | some (.error _) => .err
    | some (.ok (.prim (.bool b))) =>
      let b' := match c.kind with
        | .when => b
        | .unless => !b
      if b' then condsOut req es cs else .nsat
    | some (.ok _) => .err

def policyOut (req : Cedar.Spec.Request) (es : Ents) (p : Cedar.Spec.Policy) : Out :=
  let ps := match p.principalScope with
    | .principalScope s => scopeOK es req.principal s
  let as := match p.actionScope with
    | .actionScope s => scopeOK es req.action s
    | .actionInAny ls => ls.any (fun u => inE es req.action u)
  let rs := match p.resourceScope with
    | .resourceScope s => scopeOK es req.resource s
  if ps && as && rs then condsOut req es p.condition else .nsat

def anyNode (f : Ex → Bool) (e : Ex) : Bool := !(BenchDomains.exprAll (fun n => !f n) e)
def policyHas (f : Ex → Bool) (p : Cedar.Spec.Policy) : Bool := p.condition.any (fun c => anyNode f c.body)

def chk (b : Bool) (msg : String) : Except String Unit := if b then .ok () else .error msg

def allChecks : List (Bool × String) → Except String Unit
  | [] => .ok ()
  | (b, m) :: rest => if b then allChecks rest else .error m

/-- Checks the response of `isAuthorized` (S4) against the model outcome of every policy that
satisfies `sel`; other policies are left unchecked (treated as unknown). -/
def authzModelWith (sel : Cedar.Spec.Policy → Bool) : BenchInput.Cedar_Spec_isAuthorized → Except String Unit
  | (req, es, ps) =>
    let r := Cedar.Spec.isAuthorized req es ps
    let outs := ps.map (fun p => (p, if sel p then policyOut req es p else Out.unk))
    let det := setL r.determiningPolicies
    let erl := setL r.erroringPolicies
    let ids := (ps.map (·.id)).eraseDups
    let fullyKnown (id : String) := outs.all (fun po => po.1.id != id || po.2 != .unk)
    let isE (id : String) := outs.any (fun po => po.1.id == id && po.2 == .err)
    let isF (id : String) := outs.any (fun po => po.1.id == id && po.2 == .sat && po.1.effect == .forbid)
    let isP (id : String) := outs.any (fun po => po.1.id == id && po.2 == .sat && po.1.effect == .permit)
    let anyF := outs.any (fun po => po.2 == .sat && po.1.effect == .forbid)
    let anyP := outs.any (fun po => po.2 == .sat && po.1.effect == .permit)
    let allKnown := outs.all (fun po => po.2 != .unk)
    let isAllow := r.decision == .allow
    let checks : List (Bool × String) :=
      ids.flatMap (fun id =>
        [ (!isE id || erl.contains id, s!"policy {id} errors in the model but is not in erroringPolicies {erl}"),
          (!(fullyKnown id) || isE id || !erl.contains id, s!"policy {id} does not error in the model but is in erroringPolicies {erl}"),
          (!anyF || !isF id || det.contains id, s!"forbid policy {id} is satisfied but not in determiningPolicies {det}"),
          (!anyF || !(fullyKnown id) || isF id || !det.contains id, s!"{id} is in determiningPolicies {det} but no forbid policy with it is satisfied while a forbid applies"),
          (!isAllow || !isP id || det.contains id, s!"decision allow but satisfied permit {id} not in determiningPolicies {det}"),
          (!isAllow || !(fullyKnown id) || isP id || !det.contains id, s!"decision allow but {id} in determiningPolicies {det} is not a satisfied permit") ]) ++
      [ (!anyF || !isAllow, s!"a forbid policy is satisfied but the decision is allow"),
        (!allKnown || isAllow == (!anyF && anyP), s!"decision allow={isAllow}, expected allow={(!anyF && anyP)}"),
        (!allKnown || anyF || anyP || det.isEmpty, s!"no policy satisfied but determiningPolicies = {det}") ]
    allChecks checks

/-! ## Typechecker model (S5) -/

structure TEnv where
  ets : Cedar.Validation.EntitySchema
  acts : Cedar.Validation.ActionSchema
  ep : Cedar.Spec.EntityType
  er : Cedar.Spec.EntityType
  act : UID
  ctx : Cedar.Validation.RecordType
  /-- `(x, a)` of every `x has a` node of the policy expression. -/
  guardsAttr : List (Ex × String) := []
  /-- `(x, t)` of every `x.hasTag(t)` node of the policy expression. -/
  guardsTag : List (Ex × Ex) := []
  /-- the policy expression has an `extHasAttr` node -/
  anyExtHas : Bool := false

inductive TT where
  | k (t : CT)
  | someBool

/-- Capabilities (S5.3): produced by `has` on an optional attribute and by `hasTag`. -/
inductive Cap where
  | attr (x : Ex) (a : String)
  | tag (x : Ex) (t : Ex)
  deriving DecidableEq

abbrev Caps := List Cap
abbrev TR := Option (Except Unit (TT × Caps))
def tOk (t : CT) (c : Caps := []) : TR := some (.ok (.k t, c))
def tSB : TR := some (.ok (.someBool, []))
def tErr : TR := some (.error ())
def tBind (r : TR) (f : TT × Caps → TR) : TR :=
  match r with
  | none => none
  | some (.error _) => some (.error ())
  | some (.ok x) => f x

/-- Least upper bound: `none` = not decided by the model, `some none` = no common supertype. -/
def lubC : CT → CT → Option (Option CT)
  | .bool b1, .bool b2 => some (some (.bool (if b1 = b2 then b1 else .anyBool)))
  | .set x, .set y => (lubC x y).map (·.map .set)
  -- S5.3 does not define the common supertype of two record types (required/optional mixes).
  | .record _, .record _ => none
  -- S5.3 does not say whether two different entity types have a common supertype.
  | .entity e1, .entity e2 => if e1 = e2 then some (some (.entity e1)) else none
  | .int, .int => some (some .int)
  | .string, .string => some (some .string)
  | .ext x, .ext y => if x = y then some (some (.ext x)) else some none
  | _, _ => some none

def lubT : TT → TT → Option (Option TT)
  | .someBool, .someBool => some (some .someBool)
  | .someBool, .k (.bool _) => some (some .someBool)
  | .k (.bool _), .someBool => some (some .someBool)
  | .someBool, .k _ => some none
  | .k _, .someBool => some none
  | .k a, .k b => (lubC a b).map (·.map .k)

def litDecl (ets : Cedar.Validation.EntitySchema) (acts : Cedar.Validation.ActionSchema) (u : UID) : Bool :=
  match lookup ets u.ty with
  | some (.standard _) => true
  | some (.enum eids) => (setL eids).contains u.eid || (mapL acts).any (fun a => a.1 == u)
  | none => (mapL acts).any (fun a => a.1 == u)

/-- `some true` declared, `some false` undeclared, `none` not decided (an action type). -/
def typeDecl (ets : Cedar.Validation.EntitySchema) (acts : Cedar.Validation.ActionSchema) (ety : Cedar.Spec.EntityType) : Option Bool :=
  if (lookup ets ety).isSome then some true
  else if (mapL acts).any (fun a => a.1.ty == ety) then none
  else some false

def attrsOf (env : TEnv) : CT → Option (Option Cedar.Validation.RecordType)
  | .record r => some (some r)
  | .entity e =>
    match lookup env.ets e with
    | some (.standard se) => some (some se.attrs)
    -- S5.2/S5.3 do not state the attributes of enumerated entity types or of action types.
    | _ => none
  | _ => some none

def isActLit (env : TEnv) : Ex → Bool
  | .lit (.entityUID u) => (mapL env.acts).any (fun a => a.1 == u)
  | _ => false

def memT (env : TEnv) (a : Ex) (e1 e2 : Cedar.Spec.EntityType) : TR :=
  if isActLit env a then tSB else
  match lookup env.ets e1 with
  | some (.standard se) =>
    if e1 != e2 && !(setL se.ancestors).contains e2 then tOk (.bool .ff) else tSB
  | _ => tSB

def boolFlip : Cedar.Validation.BoolType → Cedar.Validation.BoolType
  | .tt => .ff
  | .ff => .tt
  | .anyBool => .anyBool

def isSetLit : Ex → Bool
  | .set _ => true
  | _ => false

def tcSet (ts : List TT) : TR :=
  match ts with
  | [] => tErr
  | t0 :: _ =>
    if ts.any (fun a => ts.any (fun b => match lubT a b with | some none => true | _ => false)) then tErr
    else match t0 with
      | .k t =>
        let simple := match t with
          | .bool _ | .record _ | .set _ => false
          | _ => true
        if simple && ts.all (fun a => match a with | .k u => decide (u = t) | _ => false) then tOk (.set t)
        -- S5.3 types the set "up to a common supertype" without defining it for booleans,
        -- records, nested sets or mixed entity types.
        else none
      | _ => none

def tcBin (env : TEnv) (c : Caps) (op : Cedar.Spec.BinaryOp) (a b : Ex) (ta tb : TT) : TR :=
  match op with
  | .eq =>
    match a, b with
    -- Two literals are compared before any least upper bound is sought (`typeOfEq`): equal ones
    -- are `True` and distinct ones `False`, whatever their types. Other operands get no such
    -- rule, identical or not.
    | .lit p1, .lit p2 => if p1 = p2 then tOk (.bool .tt) else tOk (.bool .ff)
    | _, _ =>
    match ta, tb with
    | .k (.entity e1), .k (.entity e2) =>
      if e1 != e2 then tOk (.bool .ff) else tOk (.bool .anyBool)
    | _, _ =>
      match lubT ta tb with
      | some (some _) => tOk (.bool .anyBool)
      | some none => tErr
      | none => none
  | .mem =>
    match ta, tb with
    | .k (.entity e1), .k (.entity e2) => memT env a e1 e2
    | .k (.entity e1), .k (.set (.entity e2)) => memT env a e1 e2
    | .k (.entity _), _ => tErr
    | _, _ => tErr
  | .hasTag | .getTag =>
    match ta, tb with
    | .k (.entity e), .k .string =>
      match lookup env.ets e with
      | some (.standard se) =>
        match se.tags with
        | none => if op == .hasTag then tOk (.bool .ff) else tErr
        | some tagTy =>
          if op == .hasTag then
            -- a boolean (subtype not settled by S5.3) that produces the tag capability
            some (.ok (.someBool, [.tag a b]))
          else if c.contains (.tag a b) then tOk tagTy
          else if !(env.guardsTag.contains (a, b)) then tErr
          -- S5.1: the exact capability list beyond what S5.3 states is unspecified, so a
          -- `hasTag` guard elsewhere in the policy may or may not have produced it here.
          else none
      -- S5.3 does not state tags of enumerated or action entity types.
      | _ => none
    | _, _ => tErr
  | .less | .lessEq =>
    match ta, tb with
    | .k .int, .k .int => tOk (.bool .anyBool)
    | .k (.ext .datetime), .k (.ext .datetime) => tOk (.bool .anyBool)
    | .k (.ext .duration), .k (.ext .duration) => tOk (.bool .anyBool)
    | _, _ => tErr
  | .add | .sub | .mul =>
    match ta, tb with
    | .k .int, .k .int => tOk .int
    | _, _ => tErr
  | .contains =>
    match ta with
    | .k (.set t1) =>
      match lubT (.k t1) tb with
      | some (some _) => tSB
      | some none => tErr
      | none => none
    | _ => tErr
  | .containsAll | .containsAny =>
    match ta, tb with
    | .k (.set t1), .k (.set t2) =>
      match lubC t1 t2 with
      | some (some _) => tSB
      | some none => tErr
      | none => none
    | _, _ => tErr

def tcUn (env : TEnv) (op : Cedar.Spec.UnaryOp) (t : TT) : TR :=
  match op, t with
  | .not, .k (.bool b) => tOk (.bool (boolFlip b))
  | .not, .someBool => tSB
  | .not, _ => tErr
  | .neg, .k .int => tOk .int
  | .neg, _ => tErr
  | .isEmpty, .k (.set _) => tSB
  | .isEmpty, _ => tErr
  | .like _, .k .string => tSB
  | .like _, _ => tErr
  | .is ety, .k (.entity e) =>
    match typeDecl env.ets env.acts ety with
    | some true => tOk (.bool (if e = ety then .tt else .ff))
    | some false => tErr
    -- an action entity type: S5.3 does not say whether it counts as declared for `is`
    | none => none
  | .is _, _ => tErr

def isExtT (x : Cedar.Validation.ExtType) : TT → Bool
  | .k (.ext y) => decide (x = y)
  | _ => false

/-- Typing of extension calls (S5.3 "Extension calls"), given the argument types. -/
def tcCall (f : Cedar.Spec.ExtFun) (args : List Ex) (ts : List TT) : TR :=
  let need (xs : List Cedar.Validation.ExtType) (res : TR) : TR :=
    if xs.length != ts.length then none -- S2.11: other arities are unspecified
    else if (xs.zip ts).all (fun p => isExtT p.1 p.2) then res else tErr
  match f with
  | .lessThan | .lessThanOrEqual | .greaterThan | .greaterThanOrEqual =>
    need [.decimal, .decimal] tSB
  | .isIpv4 | .isIpv6 | .isLoopback | .isMulticast => need [.ipAddr] tSB
  | .isInRange =>
    if !ts.all (isExtT .ipAddr) then tErr
    else if ts.length ≥ 2 then tSB
    -- S5.3 does not state the typing of isInRange without a range operand.
    else none
  | .offset => need [.datetime, .duration] (tOk (.ext .datetime))
  | .durationSince => need [.datetime, .datetime] (tOk (.ext .duration))
  | .toDate => need [.datetime] (tOk (.ext .datetime))
  | .toTime => need [.datetime] (tOk (.ext .duration))
  | .toMilliseconds | .toSeconds | .toMinutes | .toHours | .toDays => need [.duration] (tOk .int)
  | _ => none -- constructors are typed by tcCtor

/-- Constructors: only an accepted string literal typechecks (S5.3). -/
def tcCtor (f : Cedar.Spec.ExtFun) (args : List Ex) : TR :=
  match f, args with
  | .decimal, [.lit (.string s)] =>
    match parseDecimal s with
    | some _ => tOk (.ext .decimal)
    | none => tErr
  | .datetime, [.lit (.string s)] =>
    match parseDatetime s with
    | .ok v => if inRange v then tOk (.ext .datetime) else tErr
    | .bad => tErr
    | .unk => none
  | .duration, [.lit (.string s)] =>
    match parseDuration s with
    | .ok _ => tOk (.ext .duration)
    | .bad => tErr
    | .unk => none
  | .ip, [.lit (.string s)] =>
    match parseIP s with
    | .ok _ => tOk (.ext .ipAddr)
    | .bad => tErr
    | .unk => none
  | .decimal, [_] => tErr
  | .datetime, [_] => tErr
  | .duration, [_] => tErr
  | .ip, [_] => tErr
  | _, _ => none

mutual
def tc (env : TEnv) (c : Caps) : Ex → TR
  | .lit (.bool true) => tOk (.bool .tt)
  | .lit (.bool false) => tOk (.bool .ff)
  | .lit (.int _) => tOk .int
  | .lit (.string _) => tOk .string
  | .lit (.entityUID u) => if litDecl env.ets env.acts u then tOk (.entity u.ty) else tErr
  | .var .principal => tOk (.entity env.ep)
  | .var .resource => tOk (.entity env.er)
  | .var .context => tOk (.record env.ctx)
  | .var .action => tOk (.entity env.act.ty)
  | .ite g t e => tBind (tc env c g) fun (tg, cg) =>
    match tg with
    | .k (.bool .tt) => tBind (tc env (c ++ cg) t) fun (t1, _) => some (.ok (t1, []))
    | .k (.bool .ff) => tBind (tc env c e) fun (t2, _) => some (.ok (t2, []))
    | .k (.bool .anyBool) =>
      tBind (tc env (c ++ cg) t) fun (t1, _) => tBind (tc env c e) fun (t2, _) =>
        match lubT t1 t2 with
        | some (some r) => some (.ok (r, []))
        | some none => tErr
        | none => none
    -- the guard's boolean subtype is not decided by the model, so which branches are typed
    -- (S5.3 `if`) is not known
    | .someBool => none
    | .k _ => tErr
  | .and a b => tBind (tc env c a) fun (ta, ca) =>
    match ta with
    | .k (.bool .ff) => tOk (.bool .ff)
    | .k (.bool bt) => tBind (tc env (c ++ ca) b) fun (tb, cb) =>
      match tb with
      | .k (.bool .ff) => tOk (.bool .ff)
      | .k (.bool .tt) => tOk (.bool (if bt = .tt then .tt else .anyBool)) (ca ++ cb)
      | .k (.bool .anyBool) => tOk (.bool .anyBool) (ca ++ cb)
      | .someBool => tSB
      | .k _ => tErr
    -- left subtype not decided: whether the right side is typed (S5.3 `&&`) is not known
    | .someBool => none
    | .k _ => tErr
  | .or a b => tBind (tc env c a) fun (ta, _) =>
    match ta with
    | .k (.bool .tt) => tOk (.bool .tt)
    | .k (.bool bt) => tBind (tc env c b) fun (tb, _) =>
      match tb with
      | .k (.bool .tt) => tOk (.bool .tt)
      | .k (.bool b2) => tOk (.bool (if bt = .ff then b2 else .anyBool))
      | .someBool => tSB
      | .k _ => tErr
    -- left subtype not decided: whether the right side is typed (S5.3 `||`) is not known
    | .someBool => none
    | .k _ => tErr
  | .unaryApp op x => tBind (tc env c x) fun (tx, _) => tcUn env op tx
  | .binaryApp op a b =>
    tBind (tc env c a) fun (ta, _) => tBind (tc env c b) fun (tb, _) => tcBin env c op a b ta tb
  | .getAttr x a => tBind (tc env c x) fun (tx, _) =>
    match tx with
    | .someBool => tErr
    | .k t =>
      match attrsOf env t with
      | none => none
      | some none => tErr
      | some (some r) =>
        match lookup r a with
        | some (.required ty) => tOk ty
        | some (.optional ty) =>
          if c.contains (.attr x a) then tOk ty
          -- no `x has a` (and no `has` path) anywhere in the policy: no guard can have
          -- produced the capability, so the access is an error (S5.3).
          else if !(env.guardsAttr.contains (x, a)) && !env.anyExtHas then tErr
          -- S5.1: the exact capability list beyond what S5.3 states is unspecified, so a
          -- guard elsewhere in the policy may or may not reach this place.
          else none
        | none => tErr
  | .hasAttr x a => tBind (tc env c x) fun (tx, _) =>
    match tx with
    | .someBool => tErr
    | .k t =>
      match attrsOf env t with
      | none => none
      | some none => tErr
      | some (some r) =>
        -- `True` when the capability is held, or the attribute is required of a record (an
        -- entity's attributes are required only of an entity that exists); else boolean, with the
        -- capability (`hasAttrInRecord`).
        let known := match t with | .record _ => true | _ => false
        match lookup r a with
        | some q =>
          let req := match q with | .required _ => true | _ => false
          if c.contains (.attr x a) || (req && known) then tOk (.bool .tt)
          else tOk (.bool .anyBool) [.attr x a]
        | none => tOk (.bool .ff)
  -- S5.3 gives no typing rule for `has` with an attribute path.
  | .extHasAttr _ _ _ => none
  | .set ls =>
    match tcL env c ls with
    | none => none
    | some (.error _) => tErr
    | some (.ok ts) => tcSet ts
  | .record m =>
    match tcP env c m with
    | none => none
    | some (.error _) => tErr
    | some (.ok kvs) =>
      match mkSortedMap kvs with
      | none => none -- S2.10: repeated attribute names are unspecified
      | some l => tOk (.record (.mk (l.map (fun kv => (kv.1, .required kv.2)))))
  | .call f args =>
    match f with
    | .decimal | .ip | .datetime | .duration => tcCtor f args
    | _ =>
      match tcL env c args with
      | none => none
      | some (.error _) => tErr
      | some (.ok ts) => tcCall f args ts
def tcL (env : TEnv) (c : Caps) : List Ex → Option (Except Unit (List TT))
  | [] => some (.ok [])
  | x :: xs =>
    match tc env c x with
    | none => none
    | some (.error _) => some (.error ())
    | some (.ok (t, _)) =>
      match tcL env c xs with
      | none => none
      | some (.error _) => some (.error ())
      | some (.ok ts) => some (.ok (t :: ts))
def tcP (env : TEnv) (c : Caps) : List (String × Ex) → Option (Except Unit (List (String × CT)))
  | [] => some (.ok [])
  | (a, x) :: xs =>
    match tc env c x with
    | none => none
    | some (.error _) => some (.error ())
    -- a boolean field whose subtype the model does not decide: the record type is not known
    | some (.ok (.someBool, _)) => none
    | some (.ok (.k t, _)) =>
      match tcP env c xs with
      | none => none
      | some (.error _) => some (.error ())
      | some (.ok ts) => some (.ok ((a, t) :: ts))
end

mutual
def substA (A : UID) : Ex → Ex
  | .lit p => .lit p
  | .var .action => .lit (.entityUID A)
  | .var v => .var v
  | .ite c t e => .ite (substA A c) (substA A t) (substA A e)
  | .and a b => .and (substA A a) (substA A b)
  | .or a b => .or (substA A a) (substA A b)
  | .unaryApp op x => .unaryApp op (substA A x)
  | .binaryApp op a b => .binaryApp op (substA A a) (substA A b)
  | .getAttr x a => .getAttr (substA A x) a
  | .hasAttr x a => .hasAttr (substA A x) a
  | .extHasAttr x a as => .extHasAttr (substA A x) a as
  | .set ls => .set (substAL A ls)
  | .record m => .record (substAP A m)
  | .call f args => .call f (substAL A args)
def substAL (A : UID) : List Ex → List Ex
  | [] => []
  | x :: xs => substA A x :: substAL A xs
def substAP (A : UID) : List (String × Ex) → List (String × Ex)
  | [] => []
  | (a, x) :: xs => (a, substA A x) :: substAP A xs
end

mutual
/-- Every node of an expression. -/
def allNodes : Ex → List Ex
  | e@(.lit _) => [e]
  | e@(.var _) => [e]
  | e@(.ite c t f) => e :: (allNodes c ++ allNodes t ++ allNodes f)
  | e@(.and a b) => e :: (allNodes a ++ allNodes b)
  | e@(.or a b) => e :: (allNodes a ++ allNodes b)
  | e@(.unaryApp _ x) => e :: allNodes x
  | e@(.binaryApp _ a b) => e :: (allNodes a ++ allNodes b)
  | e@(.getAttr x _) => e :: allNodes x
  | e@(.hasAttr x _) => e :: allNodes x
  | e@(.extHasAttr x _ _) => e :: allNodes x
  | e@(.set ls) => e :: allNodesL ls
  | e@(.record m) => e :: allNodesP m
  | e@(.call _ args) => e :: allNodesL args
def allNodesL : List Ex → List Ex
  | [] => []
  | x :: xs => allNodes x ++ allNodesL xs
def allNodesP : List (String × Ex) → List Ex
  | [] => []
  | (_, x) :: xs => allNodes x ++ allNodesP xs
end

-- The nodes that are typed whenever their part of the policy conjunction is typed: descent
-- stops at `&&`, `||`, `if` (short-circuit typing) and `==` (identical operands, S5.3).
mutual
def reachNodes : Ex → List Ex
  | e@(.unaryApp _ x) => e :: reachNodes x
  | e@(.binaryApp .eq _ _) => [e]
  | e@(.binaryApp _ a b) => e :: (reachNodes a ++ reachNodes b)
  | e@(.getAttr x _) => e :: reachNodes x
  | e@(.hasAttr x _) => e :: reachNodes x
  | e@(.set ls) => e :: reachNodesL ls
  | e@(.record m) => e :: reachNodesP m
  | e@(.call _ args) => e :: reachNodesL args
  | e => [e]
def reachNodesL : List Ex → List Ex
  | [] => []
  | x :: xs => reachNodes x ++ reachNodesL xs
def reachNodesP : List (String × Ex) → List Ex
  | [] => []
  | (_, x) :: xs => reachNodes x ++ reachNodesP xs
end

def withGuards (env : TEnv) (x : Ex) : TEnv :=
  let ns := allNodes x
  { env with
    guardsAttr := ns.filterMap (fun n => match n with | .hasAttr y a => some (y, a) | _ => none)
    guardsTag := ns.filterMap (fun n => match n with | .binaryApp .hasTag y t => some (y, t) | _ => none)
    anyExtHas := ns.any (fun n => match n with | .extHasAttr _ _ _ => true | _ => false) }

def scopeExpr (v : Ex) : Cedar.Spec.Scope → Ex
  | .any => .lit (.bool true)
  | .eq u => .binaryApp .eq v (.lit (.entityUID u))
  | .mem u => .binaryApp .mem v (.lit (.entityUID u))
  | .is ety => .unaryApp (.is ety) v
  | .isMem ety u => .and (.unaryApp (.is ety) v) (.binaryApp .mem v (.lit (.entityUID u)))

def conj : List Ex → Ex
  | [] => .lit (.bool true)
  | [x] => x
  | x :: xs => .and x (conj xs)

/-- The policy as one expression (S3), with `action` replaced by `A` (S7). -/
def policyTExpr (A : UID) (p : Cedar.Spec.Policy) : Option Ex :=
  let pe := match p.principalScope with
    | .principalScope s => scopeExpr (.var .principal) s
  let re := match p.resourceScope with
    | .resourceScope s => scopeExpr (.var .resource) s
  let ae : Option Ex := match p.actionScope with
    | .actionScope s => some (scopeExpr (.lit (.entityUID A)) s)
    | .actionInAny ls =>
      some (.binaryApp .mem (.lit (.entityUID A)) (.set (ls.map (fun u => .lit (.entityUID u)))))
  ae.map fun ae =>
    let conds := p.condition.map fun c => match c.kind with
      | .when => substA A c.body
      | .unless => .unaryApp .not (substA A c.body)
    conj (pe :: ae :: re :: conds)

def scopeUndecl (s : Cedar.Validation.Schema) : Cedar.Spec.Scope → Bool
  | .any => false
  | .eq u => !litDecl s.ets s.acts u
  | .mem u => !litDecl s.ets s.acts u
  | .is ety => typeDecl s.ets s.acts ety == some false
  | .isMem ety u => typeDecl s.ets s.acts ety == some false || !litDecl s.ets s.acts u

def nodeUndecl (s : Cedar.Validation.Schema) : Ex → Bool
  | .lit (.entityUID u) => !litDecl s.ets s.acts u
  | .unaryApp (.is ety) _ => typeDecl s.ets s.acts ety == some false
  | _ => false

/-- The policy references an undeclared entity type, action or entity (S5.2, S7). -/
def undeclared (s : Cedar.Validation.Schema) (p : Cedar.Spec.Policy) : Bool :=
  (match p.principalScope with | .principalScope sc => scopeUndecl s sc) ||
  (match p.resourceScope with | .resourceScope sc => scopeUndecl s sc) ||
  (match p.actionScope with
    | .actionScope sc => scopeUndecl s sc
    | .actionInAny ls => ls.any (fun u => !litDecl s.ets s.acts u)) ||
  p.condition.any (fun c => anyNode (nodeUndecl s) c.body)

def envs (s : Cedar.Validation.Schema) : List TEnv :=
  (mapL s.acts).flatMap fun ae =>
    (setL ae.2.appliesToPrincipal).flatMap fun ep =>
      (setL ae.2.appliesToResource).map fun er =>
        { ets := s.ets, acts := s.acts, ep := ep, er := er, act := ae.1, ctx := ae.2.context }

inductive VOut where
  | pass | terr | imp | unk
  deriving DecidableEq

def policyVOut (s : Cedar.Validation.Schema) (p : Cedar.Spec.Policy) : VOut :=
  if undeclared s p then .terr else
  -- 0 unknown, 1 type error, 2 False, 3 boolean not False, 4 boolean (subtype unknown)
  let rs : List Nat := (envs s).map fun env =>
    match policyTExpr env.act p with
    | none => 0
    | some x =>
      match tc (withGuards env x) [] x with
      | none => 0
      | some (.error _) => 1
      | some (.ok (.k (.bool .ff), _)) => 2
      | some (.ok (.k (.bool _), _)) => 3
      | some (.ok (.someBool, _)) => 4
      | some (.ok (.k _, _)) => 1
  if rs.isEmpty then .unk
  else if rs.contains 1 then .terr
  else if rs.contains 0 then .unk
  else if rs.all (· == 2) then .imp
  else if rs.contains 3 then .pass
  else .unk

def validateModelWith (sel : Cedar.Spec.Policy → Bool) : BenchInput.Cedar_Validation_validate → Except String Unit
  | (ps, schema) =>
    let outs := ps.map (fun p => (p, if sel p then policyVOut schema p else VOut.unk))
    let res := Cedar.Validation.validate ps schema
    let allPass := outs.all (fun po => po.2 == .pass)
    let anyFail := outs.any (fun po => po.2 == .terr || po.2 == .imp)
    match res with
    | .ok () =>
      chk (!anyFail) s!"validate gave ok, but policy {(outs.filter (fun po => po.2 == .terr || po.2 == .imp)).map (·.1.id)} fails in the model"
    | .error e =>
      if allPass then .error s!"validate gave {reprStr e}, but every policy passes in the model"
      else match e with
        | .typeError pid _ =>
          chk (outs.any (fun po => po.1.id == pid && (po.2 == .terr || po.2 == .unk)))
            s!"validate reported typeError for {pid}, but no such policy has a type error in the model"
        | .impossiblePolicy pid =>
          chk (outs.any (fun po => po.1.id == pid && (po.2 == .imp || po.2 == .unk)))
            s!"validate reported impossiblePolicy for {pid}, but no such policy is impossible in the model"
        | .levelError pid => .error s!"validate reported levelError {pid}"

/-! ## Node selectors -/

def isLogicNode : Ex → Bool
  | .ite _ _ _ | .and _ _ | .or _ _ | .unaryApp .not _ => true
  | _ => false
def isEqNode : Ex → Bool
  | .binaryApp .eq _ _ => true
  | _ => false
def isArithNode : Ex → Bool
  | .binaryApp .add _ _ | .binaryApp .sub _ _ | .binaryApp .mul _ _
  | .binaryApp .less _ _ | .binaryApp .lessEq _ _ | .unaryApp .neg _ => true
  | _ => false
def isMemNode : Ex → Bool
  | .binaryApp .mem _ _ => true
  | _ => false
def isAttrNode : Ex → Bool
  | .getAttr _ _ | .hasAttr _ _ | .extHasAttr _ _ _ => true
  | _ => false
def isTagNode : Ex → Bool
  | .binaryApp .hasTag _ _ | .binaryApp .getTag _ _ => true
  | _ => false
def isIsLikeNode : Ex → Bool
  | .unaryApp (.is _) _ | .unaryApp (.like _) _ => true
  | _ => false
def isSetNode : Ex → Bool
  | .set _ | .binaryApp .contains _ _ | .binaryApp .containsAll _ _
  | .binaryApp .containsAny _ _ | .unaryApp .isEmpty _ => true
  | _ => false
def isRecordNode : Ex → Bool
  | .record _ => true
  | _ => false
def isCallNode : Ex → Bool
  | .call _ _ => true
  | _ => false
def isVarLitNode : Ex → Bool
  | .lit _ | .var _ => true
  | _ => false

/-! ## isAuthorized properties (S2–S4) -/

/-- S4: an empty policy list gives deny with empty sets. -/
def authzEmptyDeny : BenchInput.Cedar_Spec_isAuthorized → Except String Unit
  | (req, es, ps) =>
    if !ps.isEmpty then .ok () else
    let r := Cedar.Spec.isAuthorized req es ps
    chk (r.decision == .deny && (setL r.determiningPolicies).isEmpty && (setL r.erroringPolicies).isEmpty)
      s!"empty policy list gave {reprStr r}"

/-- S4: the result does not depend on the order of the policies. -/
def authzOrderIndependent : BenchInput.Cedar_Spec_isAuthorized → Except String Unit
  | (req, es, ps) =>
    let r1 := Cedar.Spec.isAuthorized req es ps
    let r2 := Cedar.Spec.isAuthorized req es ps.reverse
    chk (decide (r1 = r2)) s!"policies in order gave {reprStr r1}, reversed gave {reprStr r2}"

/-- S4: the result does not depend on duplicate policies. -/
def authzDuplicatesIndependent : BenchInput.Cedar_Spec_isAuthorized → Except String Unit
  | (req, es, ps) =>
    let r1 := Cedar.Spec.isAuthorized req es ps
    let r2 := Cedar.Spec.isAuthorized req es (ps ++ ps)
    chk (decide (r1 = r2)) s!"policies gave {reprStr r1}, policies twice gave {reprStr r2}"

/-- S4: determining policies are satisfied policies of the deciding effect; erroring policies are
policies of the store. -/
def authzResponseStructure : BenchInput.Cedar_Spec_isAuthorized → Except String Unit
  | (req, es, ps) =>
    let r := Cedar.Spec.isAuthorized req es ps
    let det := setL r.determiningPolicies
    let erl := setL r.erroringPolicies
    let hasEff (id : String) (e : Cedar.Spec.Effect) := ps.any (fun p => p.id == id && p.effect == e)
    allChecks [
      (r.decision != .allow || !det.isEmpty, s!"decision allow with empty determiningPolicies"),
      (det.all (fun id => hasEff id (if r.decision == .allow then .permit else .forbid)),
        s!"determiningPolicies {det} contain an id with no policy of the deciding effect"),
      (erl.all (fun id => ps.any (fun p => p.id == id)), s!"erroringPolicies {erl} contain an unknown id") ]

def authzModel := authzModelWith (fun _ => true)
def authzLogic := authzModelWith (policyHas isLogicNode)
def authzEq := authzModelWith (policyHas isEqNode)
def authzArith := authzModelWith (policyHas isArithNode)
def authzMem := authzModelWith (policyHas isMemNode)
def authzAttr := authzModelWith (policyHas isAttrNode)
def authzTag := authzModelWith (policyHas isTagNode)
def authzIsLike := authzModelWith (policyHas isIsLikeNode)
def authzSet := authzModelWith (policyHas isSetNode)
def authzRecord := authzModelWith (policyHas isRecordNode)
def authzCall := authzModelWith (policyHas isCallNode)
def authzScopes := authzModelWith (fun p => p.condition.isEmpty)

/-! ## validate properties (S5, S7) -/

def validateEmptyOk : BenchInput.Cedar_Validation_validate → Except String Unit
  | (ps, schema) =>
    if !ps.isEmpty then .ok () else
    match Cedar.Validation.validate ps schema with
    | .ok () => .ok ()
    | .error e => .error s!"empty policy list gave {reprStr e}"

def validateNoLevelError : BenchInput.Cedar_Validation_validate → Except String Unit
  | (ps, schema) =>
    match Cedar.Validation.validate ps schema with
    | .error (.levelError pid) => .error s!"validate gave levelError {pid}"
    | _ => .ok ()

def errPid : Cedar.Validation.ValidationError → String
  | .typeError pid _ => pid
  | .levelError pid => pid
  | .impossiblePolicy pid => pid

def validateErrorPid : BenchInput.Cedar_Validation_validate → Except String Unit
  | (ps, schema) =>
    match Cedar.Validation.validate ps schema with
    | .ok () => .ok ()
    | .error e => chk (ps.any (fun p => p.id == errPid e)) s!"validate error {reprStr e} names no policy of the input"

def validateModel := validateModelWith (fun _ => true)
def validateDeclared := validateModelWith (fun p => p.condition.any (fun c => anyNode isVarLitNode c.body))
def validateTypeLogic := validateModelWith (policyHas isLogicNode)
def validateTypeEq := validateModelWith (policyHas isEqNode)
def validateTypeArith := validateModelWith (policyHas isArithNode)
def validateTypeAttr := validateModelWith (policyHas isAttrNode)
def validateTypeSet := validateModelWith (policyHas isSetNode)
def validateTypeCall := validateModelWith (policyHas isCallNode)
def validateTypeIsLike := validateModelWith (policyHas isIsLikeNode)

/-! ## validateWithLevel properties (S6, S8) -/

def vwlEmptyOk : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    if !ps.isEmpty then .ok () else
    match Cedar.Validation.validateWithLevel ps schema n with
    | .ok () => .ok ()
    | .error e => .error s!"empty policy list gave {reprStr e}"

def vwlErrorPid : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    match Cedar.Validation.validateWithLevel ps schema n with
    | .ok () => .ok ()
    | .error e => chk (ps.any (fun p => p.id == errPid e)) s!"validateWithLevel error {reprStr e} names no policy of the input"

/-- S8: every check of S7 applies, and the only extra error is `levelError`. -/
def vwlRefinesValidate : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    let v := Cedar.Validation.validate ps schema
    let w := Cedar.Validation.validateWithLevel ps schema n
    match v, w with
    | .error e, .ok () => .error s!"validate gave {reprStr e} but validateWithLevel at {n} gave ok"
    | .ok (), .error (.levelError _) => .ok ()
    | .ok (), .error e => .error s!"validate gave ok but validateWithLevel at {n} gave {reprStr e}"
    | _, _ => .ok ()


def scopeDeref : Cedar.Spec.Scope → Bool
  | .mem _ | .isMem _ _ => true
  | _ => false

def derefNode : Ex → Bool
  | .getAttr _ _ | .hasAttr _ _ | .extHasAttr _ _ _ => true
  | .binaryApp .mem _ _ | .binaryApp .hasTag _ _ | .binaryApp .getTag _ _ => true
  | _ => false

def policyDerefFree (p : Cedar.Spec.Policy) : Bool :=
  !(match p.principalScope with | .principalScope s => scopeDeref s) &&
  !(match p.resourceScope with | .resourceScope s => scopeDeref s) &&
  !(match p.actionScope with
    | .actionScope s => scopeDeref s
    | .actionInAny _ => true) &&
  !p.condition.any (fun c => anyNode derefNode c.body)

/-- S8/S6: policies with no entity-dereferencing operation pass the level check at any level,
so `validateWithLevel` accepts exactly when `validate` does. -/
def vwlNoDerefSame : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    if !ps.all policyDerefFree then .ok () else
    let v := Cedar.Validation.validate ps schema
    let w := Cedar.Validation.validateWithLevel ps schema n
    match v, w with
    | .ok (), .error e => .error s!"no dereferences, validate ok, but validateWithLevel at {n} gave {reprStr e}"
    | .error e, .ok () => .error s!"validate gave {reprStr e}, but validateWithLevel at {n} gave ok"
    | _, _ => .ok ()

def litDerefBody : Ex → Bool
  | .getAttr (.lit (.entityUID _)) _ | .hasAttr (.lit (.entityUID _)) _ => true
  | _ => false

/-- S6/S8: dereferencing an entity literal is rejected at every level. Checked where a `when`
condition's body is directly such a dereference and `validate` accepts the policies (so the body
is typed in some environment). -/
def vwlLiteralDerefRejected : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    let has := ps.any (fun p => p.condition.any (fun c => c.kind == .when && litDerefBody c.body))
    if !has then .ok () else
    match Cedar.Validation.validate ps schema with
    | .error _ => .ok ()
    | .ok () =>
      match Cedar.Validation.validateWithLevel ps schema n with
      | .error _ => .ok ()
      | .ok () => .error s!"a policy dereferences an entity literal, but validateWithLevel at {n} gave ok"

/-! ## Level model (S6, S8) -/

/-- Static type of an attribute path from a variable or entity literal (S5.2, S5.3). -/
def pathType (env : TEnv) : Ex → Option CT
  | .var .principal => some (.entity env.ep)
  | .var .resource => some (.entity env.er)
  | .var .action => some (.entity env.act.ty)
  | .var .context => some (.record env.ctx)
  | .lit (.entityUID u) => some (.entity u.ty)
  | .getAttr x a =>
    match pathType env x with
    | some t =>
      match attrsOf env t with
      | some (some r) =>
        match lookup r a with
        | some (.required ty) => some ty
        | some (.optional ty) => some ty
        | none => none
      | _ => none
    | none => none
  | _ => none

def litRooted : Ex → Bool
  | .lit (.entityUID _) => true
  | .getAttr x _ => litRooted x
  | _ => false

/-- Number of entity dereferences needed to reach the value of a path (S6: roots are the
variables and entities reached from `context`; each attribute step on an entity counts one). -/
def pathDepth (env : TEnv) : Ex → Option Nat
  | .var _ => some 0
  | .lit _ => some 0
  | .getAttr x _ =>
    match pathDepth env x, pathType env x with
    | some d, some (.entity _) => some (d + 1)
    | some d, some (.record _) => some d
    | _, _ => none
  | _ => none

inductive DV where
  | noDeref
  | lit
  | depth (k : Nat)
  | undec

/-- The dereference made at one node (S6): `.`/`has` on an entity, the first operand of
`hasTag`/`getTag`, the left operand of `in`. -/
def derefV (env : TEnv) (n : Ex) : DV :=
  let onEntity (x : Ex) (recordFree : Bool) : DV :=
    match pathType env x with
    | some (.entity _) =>
      if litRooted x then .lit else
      match pathDepth env x with
      | some d => .depth (d + 1)
      | none => .undec
    | some (.record _) => if recordFree then .noDeref else .undec
    | _ => .undec -- not an attribute path: the operand's type is not decided here
  match n with
  | .getAttr x _ => onEntity x true
  | .hasAttr x _ => onEntity x true
  | .extHasAttr _ _ _ => .undec -- S6 does not describe attribute paths in `has`
  | .binaryApp .hasTag x _ => onEntity x false
  | .binaryApp .getTag x _ => onEntity x false
  | .binaryApp .mem x _ => onEntity x false
  | _ => .noDeref

/-- Conjunction parts of the policy (S3), with the variable `action` kept as a root. -/
def scopeParts (v : Ex) : Cedar.Spec.Scope → List Ex
  | .isMem ety u => [.unaryApp (.is ety) v, .binaryApp .mem v (.lit (.entityUID u))]
  | s => [scopeExpr v s]

def policyParts (p : Cedar.Spec.Policy) : List Ex :=
  (match p.principalScope with | .principalScope s => scopeParts (.var .principal) s) ++
  (match p.actionScope with
    | .actionScope s => scopeParts (.var .action) s
    | .actionInAny ls => [.binaryApp .mem (.var .action) (.set (ls.map (fun u => .lit (.entityUID u))))]) ++
  (match p.resourceScope with | .resourceScope s => scopeParts (.var .resource) s) ++
  p.condition.map (fun c => match c.kind with
    | .when => c.body
    | .unless => .unaryApp .not c.body)

/-- 1: within level `n` in every environment; 2: exceeds it (or dereferences an entity
literal) at a node typed whenever the policy is not False, in every environment; 0: not decided. -/
def levelVerdict (s : Cedar.Validation.Schema) (n : Nat) (p : Cedar.Spec.Policy) : Nat :=
  let parts := policyParts p
  let es := envs s
  let passE (env : TEnv) := (parts.flatMap allNodes).all (fun x => match derefV env x with
    | .noDeref => true
    | .depth k => decide (k ≤ n)
    | _ => false)
  let exceedE (env : TEnv) := (parts.flatMap reachNodes).any (fun x => match derefV env x with
    | .lit => true
    | .depth k => decide (k > n)
    | _ => false)
  if es.isEmpty then 0
  else if es.all passE then 1
  else if es.all exceedE then 2
  else 0

/-- S6: a policy passes the level check iff it has no dereference chain longer than the level
and no entity-literal dereference. Checked where `validate` accepts the policies: then each
policy is typed in full in some environment (it is not False everywhere, S7). -/
def vwlLevelChain : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    match Cedar.Validation.validate ps schema with
    | .error _ => .ok () -- S8: which error is reported when checks fail together is unspecified
    | .ok () =>
      let vs := ps.map (levelVerdict schema n)
      let w := Cedar.Validation.validateWithLevel ps schema n
      match w with
      | .ok () => chk (!vs.contains 2) s!"a policy exceeds level {n} (or dereferences an entity literal) but validateWithLevel gave ok"
      | .error e => chk (!vs.all (· == 1)) s!"every policy stays within level {n} but validateWithLevel gave {reprStr e}"

/-- S8: when the policies typecheck, `validateWithLevel` gives `.levelError pid` exactly for a
policy `pid` exceeding the level. -/
def vwlLevelErrorExact : BenchInput.Cedar_Validation_validateWithLevel → Except String Unit
  | (ps, schema, n) =>
    match Cedar.Validation.validate ps schema with
    | .error _ => .ok () -- S8: the error reported when several checks fail is unspecified
    | .ok () =>
      let vs := ps.map (fun p => (p, levelVerdict schema n p))
      match Cedar.Validation.validateWithLevel ps schema n with
      | .ok () => chk (!vs.any (fun pv => pv.2 == 2)) s!"policy {(vs.filter (fun pv => pv.2 == 2)).map (·.1.id)} exceeds level {n} but the result is ok"
      | .error (.levelError pid) =>
        chk (vs.any (fun pv => pv.1.id == pid && pv.2 != 1)) s!"levelError {pid}, but every policy with that id is within level {n}"
      | .error e => .error s!"policies typecheck but validateWithLevel gave {reprStr e}"

def isIpCallNode : Ex → Bool
  | .call .ip _ | .call .isIpv4 _ | .call .isIpv6 _ | .call .isInRange _ => true
  | _ => false

def authzIp := authzModelWith (policyHas isIpCallNode)
def validateTypeTag := validateModelWith (policyHas isTagNode)

end BenchProps
