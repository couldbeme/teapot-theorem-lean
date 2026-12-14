import Mathlib

/-!
# A kernel re-check of the finite inequalities of the upper certificate (statement U(q₀))

This file is a second exact checker for the certificate `cert_q15311157006560145.json` of the paper's Theorem 1,
written in Lean and run by the Lean kernel (`decide +kernel`). It checks only finite statements about integers:

* the cover: the tree walk from the root `R`, with the prefix test and the periodic-leaf test (Definition 1 decided
  inside the word), demanding a record or a split for every admissible child and every admissible periodic leaf;
* skip records: `τ_b q₀ ≥ 1` and positivity of `g_w` (or `P_wC`) on `[0, τ_b]` by a dyadic Lipschitz cover;
* certified records: the bracket `D_hi(τ_a) < 0`, the safe radius `ρ² q₀ > 1` or `ρ² ≥ τ_a`, the arc
  inequalities `max(|Q(t(u))|², |Q(t(v))|²) ≥ (T + m + L γ)²` on every arc of both quarter trees, and winding
  number `1` of the polygon of exact values, counted by signed crossings of the positive real axis.

What these inequalities mean (Rouché's theorem, the argument principle, the arc and chord geometry, the tail bound)
is the pen proof of Section 3 of the paper; it is NOT formalised here. The theorem proved in this file is only that
the Boolean checker `checkCert` returns `true` on the certificate data.

All arithmetic is on `Int`/`Nat` (no rationals, no floating point). Rationals of the certificate are pairs
`(numerator, denominator)`. Dyadic tree leaves are pairs `(D, i)` for the interval `[i/2^D, (i+1)/2^D]`.
-/

namespace TeapotUpper

/-- Letters. -/
inductive USym
  | L
  | C
  | R
  deriving DecidableEq, Repr

open USym

/-- `L < C < R`. -/
def rank : USym → ℕ
  | L => 0
  | C => 1
  | R => 2

/-- `gtAtDiff a b odd`: `some true` if `a > b` is decided at the first difference of `a` and `b` in the twisted
order (`odd` = parity of the number of `R` in the common prefix so far), `some false` if `a < b` is decided there,
`none` if they agree on the common length. -/
def gtAtDiff : List USym → List USym → Bool → Option Bool
  | x :: xs, y :: ys, odd =>
    if x = y then gtAtDiff xs ys (odd ^^ (x == R)) else some (decide (rank y < rank x) != odd)
  | _, _, _ => none

/-- `false` if no kneading sequence starts with `w`: `w` does not start with `R`, or some shift of `w` is already
decided greater than `w` inside `w`. -/
def prefixOk (w : List USym) : Bool :=
  w.head? == some R && (List.range w.length).all (fun k => k == 0 || gtAtDiff (w.drop k) w false != some true)

/-- `false` if the periodic word `w C` is inadmissible because a shift is decided greater at or before its `C`. -/
def leafOk (w : List USym) : Bool :=
  let c := w ++ [C]
  (List.range c.length).all (fun k => k == 0 || gtAtDiff (c.drop k) c false != some true)

/-- Kneading coefficients `θ_0, ..., θ_|w|`. -/
def theta (w : List USym) : List ℤ := w.scanl (fun acc x => if x = R then -acc else acc) 1

/-- Coefficients of `g_w(t) = (1 - t) Q_w(t) - t^(d+1)`. -/
def gcoef (th : List ℤ) : List ℤ :=
  match th with
  | [] => []
  | a :: _ => a :: (List.zipWith (fun x y => x - y) th.tail th) ++ [-(th.getLast?.getD 0) - 1]

/-- Homogeneous evaluation `Σ c_k X^k Y^(n-k)`, `n = |c| - 1`, by `hom (a :: cs) = a Y^|cs| + X hom cs`. -/
def hom : List ℤ → ℤ → ℕ → ℤ
  | [], _, _ => 0
  | a :: cs, X, Y => a * ((Y ^ cs.length : ℕ) : ℤ) + X * hom cs X Y

/-- Numerator `Σ_(k≥1) k |c_k| P^(k-1) Q^(n-k+1)` of the Lipschitz constant `Σ k |c_k| (P/Q)^(k-1)`, whose
denominator is `Q^n`, `n = |c| - 1`. -/
def lipNum (c : List ℤ) (P Q : ℕ) : ℕ :=
  let n := c.length - 1
  ((List.range c.length).zip c).foldl
    (fun acc kc => if kc.1 = 0 then acc else acc + kc.1 * kc.2.natAbs * P ^ (kc.1 - 1) * Q ^ (n - kc.1 + 1)) 0

/-! ## Dyadic trees -/

/-- Bits of `N`, most significant first, `len` of them. -/
def toBits (N : ℕ) : ℕ → List Bool
  | 0 => []
  | len + 1 => N.testBit len :: toBits N len

/-- Preorder parse (`true` = split at the midpoint, `false` = leaf) of the interval `[i/2^D, (i+1)/2^D]`; returns the
leaves in order and the unread bits. `fuel` bounds the depth. -/
def parse : ℕ → List Bool → ℕ → ℕ → Option (List (ℕ × ℕ) × List Bool)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | _ + 1, false :: rest, D, i => some ([(D, i)], rest)
  | n + 1, true :: rest, D, i =>
    match parse n rest (D + 1) (2 * i) with
    | none => none
    | some (l1, r1) =>
      match parse n r1 (D + 1) (2 * i + 1) with
      | none => none
      | some (l2, r2) => some (l1 ++ l2, r2)

/-- The leaves of a tree given as `(N, len)`, if it parses with no trailing bits (depth at most 64). -/
def leavesOf (N len : ℕ) : Option (List (ℕ × ℕ)) :=
  match parse 66 (toBits N len) 0 0 with
  | some (l, []) => some l
  | _ => none

/-! ## Segment positivity (skip records): `f > 0` on `[0, τ]`, `τ = bp/bq` -/

/-- On each leaf `[i/2^D, (i+1)/2^D]` of the tree, with `x₁ = τ i/2^D`, `x₂ = τ (i+1)/2^D`:
`max(f(x₁), f(x₂)) > L (x₂ - x₁)`, `L = Σ k |f_k| τ^(k-1)`. In integers, with `Y = bq 2^D` and `n = deg f`:
`max(H₁, H₂) bq^n > LN bp Y^(n-1)`, `H = hom f (bp i) Y`, `LN = lipNum f bp bq`. -/
def segOk (f : List ℤ) (bp bq N len : ℕ) : Bool :=
  let n := f.length - 1
  let LN := lipNum f bp bq
  match leavesOf N len with
  | none => false
  | some ls => decide (1 ≤ n) && ls.all (fun Di =>
      let Y := bq * 2 ^ Di.1
      let H1 := hom f ((bp * Di.2 : ℕ) : ℤ) Y
      let H2 := hom f ((bp * (Di.2 + 1) : ℕ) : ℤ) Y
      decide (((LN * bp * Y ^ (n - 1) : ℕ) : ℤ) < max H1 H2 * ((bq ^ n : ℕ) : ℤ)))

/-! ## Circles -/

/-- The value of `Q` at `t = (p/q) i^quarter (1 + i u)/(1 - i u)`, `u = a/b`, as `(X, Y, M)` with
`Q(t) = (X + iY)/Dn^d` and `M = Dn^(2d)`, `Dn = q (a² + b²)`, `d = deg Q`. Horner from the top coefficient. -/
def circleValue (c : List ℤ) (p q a b : ℕ) (quarter : Bool) : ℤ × ℤ × ℕ :=
  let zx0 : ℤ := (p : ℤ) * ((b : ℤ) * b - (a : ℤ) * a)
  let zy0 : ℤ := 2 * (p : ℤ) * a * b
  let zx := if quarter then -zy0 else zx0
  let zy := if quarter then zx0 else zy0
  let Dn : ℕ := q * (a * a + b * b)
  let d := c.length - 1
  let rc := c.reverse
  let step : (ℤ × ℤ × ℕ) → ℤ → (ℤ × ℤ × ℕ) := fun s cj =>
    (s.1 * zx - s.2.1 * zy + cj * ((Dn ^ (s.2.2 + 1) : ℕ) : ℤ), s.1 * zy + s.2.1 * zx, s.2.2 + 1)
  let r := rc.tail.foldl step (rc.head?.getD 0, 0, 0)
  (r.1, r.2.1, Dn ^ (2 * d))

/-- `|Q|² ≥ R²` at a value `(X, Y, M)`, with `R = Rn/Rd`: `(X² + Y²) Rd² ≥ Rn² M`. -/
def bigEnough (v : ℤ × ℤ × ℕ) (Rn Rd : ℕ) : Bool :=
  decide (((Rn * Rn * v.2.2 : ℕ) : ℤ) ≤ (v.1 * v.1 + v.2.1 * v.2.1) * ((Rd * Rd : ℕ) : ℤ))

/-- One quarter: walk the leaves `[i/2^D, (i+1)/2^D]` in order, check the arc inequality with
`R = T + m + L γ`, `γ = 2 ρ (v - u)/(1 + u²) = 2 rp 2^D / (rq (2^(2D) + i²))`, and return the values at the right
endpoints. `T = Tn/Td`, `m = mp/mq`, `L = LN/rq^d`; common denominator
`Rd = Td mq rq^(d+1) (2^(2D) + i²)`. -/
def quarterVals (c : List ℤ) (rp rq Tn Td mp mq LN : ℕ) (quarter : Bool) :
    List (ℕ × ℕ) → (ℤ × ℤ × ℕ) → Option (List (ℤ × ℤ))
  | [], _ => some []
  | (D, i) :: rest, prev =>
    let d := c.length - 1
    let v := circleValue c rp rq (i + 1) (2 ^ D) quarter
    let E : ℕ := 2 ^ (2 * D) + i * i
    let base : ℕ := rq ^ (d + 1) * E
    let Rd : ℕ := Td * mq * base
    let Rn : ℕ := Tn * mq * base + mp * Td * base + LN * 2 * rp * 2 ^ D * Td * mq
    if bigEnough prev Rn Rd || bigEnough v Rn Rd then
      match quarterVals c rp rq Tn Td mp mq LN quarter rest v with
      | none => none
      | some vs => some ((v.1, v.2.1) :: vs)
    else none

/-- Signed crossings of the positive real axis by the closed polygon (the verifier's winding count). -/
def winding (pts : List (ℤ × ℤ)) : ℤ :=
  let nxt := pts.tail ++ pts.take 1
  (pts.zip nxt).foldl (fun acc pq =>
    let x0 := pq.1.1; let y0 := pq.1.2; let x1 := pq.2.1; let y1 := pq.2.2
    let cr := x0 * y1 - x1 * y0
    if decide (y0 ≤ 0) && decide (0 < y1) && decide (0 < cr) then acc + 1
    else if decide (y1 ≤ 0) && decide (0 < y0) && decide (cr < 0) then acc - 1
    else acc) 0

/-- A circle record: every arc check passes on both quarters and the winding number is `1`. `leaf`: `T = 0`;
otherwise `T = ρ^(d+1)/(1-ρ) = rp^(d+1)/(rq^d (rq - rp))`. -/
def circleOk (c : List ℤ) (leaf : Bool) (rp rq mp mq t0 l0 t1 l1 : ℕ) : Bool :=
  let d := c.length - 1
  let Tn : ℕ := if leaf then 0 else rp ^ (d + 1)
  let Td : ℕ := if leaf then 1 else rq ^ d * (rq - rp)
  let LN := lipNum c rp rq
  match leavesOf t0 l0, leavesOf t1 l1 with
  | some ls0, some ls1 =>
    let s0 := circleValue c rp rq 0 1 false
    let s1 := circleValue c rp rq 0 1 true
    match quarterVals c rp rq Tn Td mp mq LN false ls0 s0, quarterVals c rp rq Tn Td mp mq LN true ls1 s1 with
    | some v0, some v1 =>
      let upper := (s0.1, s0.2.1) :: (v0 ++ v1)
      let lower := ((upper.drop 1).dropLast.reverse).map (fun xy => (xy.1, -xy.2))
      winding (upper ++ lower) == 1
    | _, _ => false
  | _, _ => false

/-! ## Records and the tree -/

/-- A record of the certificate. `skip`: `τ_b = bp/bq` and the segment tree. `cert`: `τ_a = ap/aq`, `ρ = rp/rq`,
margin `m = mp/mq`, and the two quarter trees. -/
inductive Rec
  | skip (bp bq seg segLen : ℕ)
  | cert (ap aq rp rq mp mq t0 l0 t1 l1 : ℕ)

/-- The threshold `q₀ = qn/qd`. -/
def qn : ℕ := 3062231401312029
def qd : ℕ := 2000000000000000

/-- Check one record for the word `w` (`leaf = true`: the periodic word `w C`, with `Q = P_wC` and `T = 0`). -/
def checkRec (w : List USym) (leaf : Bool) : Rec → Bool
  | .skip bp bq seg segLen =>
    let th := theta w
    decide (0 < bp) && decide (bp < bq) && decide (bq * qd ≤ bp * qn) &&
      segOk (if leaf then th else gcoef th) bp bq seg segLen
  | .cert ap aq rp rq mp mq t0 l0 t1 l1 =>
    let th := theta w
    let d := w.length
    let H := hom th (ap : ℤ) aq
    decide (0 < ap) && decide (ap < aq) &&
      (if leaf then decide (H < 0) else decide (H * ((aq - ap : ℕ) : ℤ) + ((ap ^ (d + 1) : ℕ) : ℤ) < 0)) &&
      decide (0 < rp) && decide (rp < rq) &&
      (decide (rq * rq * qd < rp * rp * qn) || decide (ap * rq * rq ≤ rp * rp * aq)) &&
      decide (0 < mp) && decide (0 < mq) &&
      circleOk th leaf rp rq mp mq t0 l0 t1 l1

/-- The cylinder tree. `node r`: a terminal record for the cylinder `[w]`. `split leaf kids`: the record of the
periodic leaf `w C` (`none` if `w C` is shown inadmissible) and the children `w R`, `w L` that pass the prefix test,
in this order. -/
inductive CTree
  | node (r : Rec)
  | split (leaf : Option Rec) (kids : List CTree)

/-- The walk. At a split node the leaf record must be present exactly when `leafOk w`, and the children must be
exactly the admissible extensions `w R`, `w L` (those passing `prefixOk`), in this order. `fuel` bounds the depth. -/
def walk : ℕ → List USym → CTree → Bool
  | 0, _, _ => false
  | _ + 1, w, .node r => checkRec w false r
  | n + 1, w, .split leaf kids =>
    let leafPart : Bool :=
      match leafOk w, leaf with
      | true, some r => checkRec w true r
      | false, none => true
      | _, _ => false
    let exp := [w ++ [R], w ++ [L]].filter prefixOk
    leafPart && decide (exp.length = kids.length) &&
      (exp.zip kids).all (fun wk => walk n wk.1 wk.2)

/-- The whole certificate: the walk from the root `R`. -/
def checkCert (t : CTree) : Bool := walk 200 [R] t

end TeapotUpper
