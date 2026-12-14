import TeapotBridge.Bridge

/-!
# Part (a): a passing arc check gives the circle inequality

`circleOk` (in `TeapotBridge.UpperCore`, a verbatim copy of the L1-teapot checker) evaluates `Q = polyOf c` exactly
at the points `t(u) = ρ i^q (1 + i u)/(1 - i u)` (`u = a/b` dyadic, `q ∈ {0, 1}` the quarter), and on each arc
`[u₁, u₂]` of the two quarter trees demands `max(|Q(t(u₁))|, |Q(t(u₂))|) ≥ T + m + L γ`, with `L = Σ k |c_k| ρ^(k-1)`
and `γ = 2 ρ (u₂ - u₁)/(1 + u₁²)`. This file proves that this implies `T + m ≤ |Q(t)|` on all of `|t| = ρ`.

Ingredients, all proved here:
* `circleValue_rep`: the checker's Horner triple `(X, Y, M)` is `X + iY = D Q(t(u))`, `M = D²` with `D > 0`.
* `bigEnough_sound`: `bigEnough v Rn Rd` means `Rn/Rd ≤ |Q(t)|`.
* `parse_tiles`: the leaves of a parsed dyadic tree tile `[0, 1]` in order.
* `norm_tpt_sub_le`: the chord bound `|t(u) - t(v)| ≤ 2ρ(u₂ - u₁)/(1 + u₁²)` for `u, v ∈ [u₁, u₂]`, `u₁ ≥ 0`.
* `polyOf_lipschitz` and `lipNum_div`: `|Q(t) - Q(s)| ≤ (LN/rq^d) |t - s|` on the closed disc.
* `sphere_cover`: every point of `|t| = ρ` is `t(u)` or `conj (t(u))` for some quarter and `u ∈ [0, 1]`.
* `quarterVals_sound`: the per-arc statement `ArcGood` on every leaf, and the vertex values, for part (b).
-/

open Metric Set Filter Complex
open scoped ComplexConjugate

namespace TeapotBridge
open TeapotUpper

/-! ## Horner evaluation -/

theorem polyOf_nil (t : ℂ) : polyOf [] t = 0 := by simp [polyOf]

theorem polyOf_cons (a : ℤ) (l : List ℤ) (t : ℂ) : polyOf (a :: l) t = a + t * polyOf l t := by
  simp only [polyOf, List.length_cons]
  rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [List.getD_cons_succ]
    ring

theorem foldl_horner_reverse (l : List ℤ) (t : ℂ) :
    l.reverse.foldl (fun h (x : ℤ) => h * t + (x : ℂ)) 0 = polyOf l t := by
  induction l with
  | nil => simp [polyOf]
  | cons a l ih =>
    rw [List.reverse_cons, List.foldl_append, ih, polyOf_cons]
    simp only [List.foldl_cons, List.foldl_nil]
    ring

theorem horner_fold (zx zy : ℤ) (Dn : ℕ) (t : ℂ) (ht : (Dn : ℂ) * t = zx + zy * I) :
    ∀ (l : List ℤ) (s : ℤ × ℤ × ℕ) (h : ℂ), ((s.1 : ℂ) + s.2.1 * I = (Dn : ℂ) ^ s.2.2 * h) →
      (((l.foldl (fun s cj => (s.1 * zx - s.2.1 * zy + cj * ((Dn ^ (s.2.2 + 1) : ℕ) : ℤ),
          s.1 * zy + s.2.1 * zx, s.2.2 + 1)) s).1 : ℂ) +
        ((l.foldl (fun s cj => (s.1 * zx - s.2.1 * zy + cj * ((Dn ^ (s.2.2 + 1) : ℕ) : ℤ),
          s.1 * zy + s.2.1 * zx, s.2.2 + 1)) s).2.1 : ℂ) * I =
        (Dn : ℂ) ^ (l.foldl (fun s cj => (s.1 * zx - s.2.1 * zy + cj * ((Dn ^ (s.2.2 + 1) : ℕ) : ℤ),
          s.1 * zy + s.2.1 * zx, s.2.2 + 1)) s).2.2 * l.foldl (fun h (x : ℤ) => h * t + (x : ℂ)) h) ∧
      (l.foldl (fun s cj => (s.1 * zx - s.2.1 * zy + cj * ((Dn ^ (s.2.2 + 1) : ℕ) : ℤ),
          s.1 * zy + s.2.1 * zx, s.2.2 + 1)) s).2.2 = s.2.2 + l.length := by
  intro l
  induction l with
  | nil => intro s h hs; simp [hs]
  | cons cj l ih =>
    intro s h hs
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2⟩ := ih (s.1 * zx - s.2.1 * zy + cj * ((Dn ^ (s.2.2 + 1) : ℕ) : ℤ),
        s.1 * zy + s.2.1 * zx, s.2.2 + 1) (h * t + cj) (by
      push_cast
      linear_combination ((zx : ℂ) + zy * I) * hs - ((Dn : ℂ) ^ s.2.2 * h) * ht - (s.2.1 * zy : ℂ) * I_sq)
    exact ⟨h1, by rw [h2]; simp only; ring⟩

/-- The sample point `t(u) = ρ i^q (1 + i u)/(1 - i u)` of the quarter `q`. -/
noncomputable def tpt (ρ : ℝ) (q : Bool) (u : ℝ) : ℂ :=
  (if q then I else 1) * ((ρ : ℂ) * ((1 + u * I) / (1 - u * I)))

theorem one_sub_mul_I_ne_zero (u : ℝ) : (1 : ℂ) - u * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem tpt_scaled (p q a b : ℕ) (qr : Bool) (hq : 0 < q) (hb : 0 < b) :
    ((q * (a * a + b * b) : ℕ) : ℂ) * tpt ((p : ℝ) / q) qr ((a : ℝ) / b) =
      ((if qr then -(2 * (p : ℤ) * a * b) else (p : ℤ) * ((b : ℤ) * b - (a : ℤ) * a) : ℤ) : ℂ) +
      ((if qr then (p : ℤ) * ((b : ℤ) * b - (a : ℤ) * a) else 2 * (p : ℤ) * a * b : ℤ) : ℂ) * I := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : (b : ℂ) - a * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hb.ne' (by exact_mod_cast this)
  have key : ((1 : ℂ) + ((a : ℝ) / b : ℝ) * I) / (1 - ((a : ℝ) / b : ℝ) * I) = (b + a * I) / (b - a * I) := by
    push_cast
    rw [div_eq_div_iff (by
      intro h; apply hd; field_simp at h ⊢; linear_combination h) hd]
    field_simp
  have hsq : ((b : ℂ) + a * I) / (b - a * I) * ((a : ℂ) * a + b * b) = (b + a * I) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd]
    linear_combination ((b : ℂ) + a * I) * a * a * I_sq
  unfold tpt
  rw [key]
  push_cast
  split_ifs
  · calc ((q : ℂ) * (a * a + b * b)) * (I * (((p : ℂ) / q) * ((b + a * I) / (b - a * I))))
          = I * p * ((b + a * I) / (b - a * I) * (a * a + b * b)) := by field_simp
      _ = I * p * (b + a * I) ^ 2 := by rw [hsq]
      _ = _ := by linear_combination (I * p * a * a + 2 * p * a * b) * I_sq
  · calc ((q : ℂ) * (a * a + b * b)) * (1 * (((p : ℂ) / q) * ((b + a * I) / (b - a * I))))
          = p * ((b + a * I) / (b - a * I) * (a * a + b * b)) := by field_simp
      _ = p * (b + a * I) ^ 2 := by rw [hsq]
      _ = _ := by linear_combination (p * a * a) * I_sq

/-- `v` represents `z` with a positive scale: `X + iY = D z`, `M = D²`. -/
def Rep (v : ℤ × ℤ × ℕ) (z : ℂ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ (v.1 : ℂ) + (v.2.1 : ℂ) * I = (D : ℂ) * z ∧ (v.2.2 : ℝ) = D ^ 2

/-- The complex number of an integer pair. -/
def toC (v : ℤ × ℤ) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * I

/-- `w` is a positive multiple of `z`. -/
def RepC (w z : ℂ) : Prop := ∃ D : ℝ, 0 < D ∧ w = (D : ℂ) * z

theorem circleValue_rep (c : List ℤ) (p q a b : ℕ) (qr : Bool) (hq : 0 < q) (hb : 0 < b) :
    Rep (circleValue c p q a b qr) (polyOf c (tpt ((p : ℝ) / q) qr ((a : ℝ) / b))) := by
  set Dn : ℕ := q * (a * a + b * b) with hDn
  have hDpos : 0 < Dn := Nat.mul_pos hq (by nlinarith)
  set t := tpt ((p : ℝ) / q) qr ((a : ℝ) / b)
  have ht := tpt_scaled p q a b qr hq hb
  set zx : ℤ := if qr then -(2 * (p : ℤ) * a * b) else (p : ℤ) * ((b : ℤ) * b - (a : ℤ) * a) with hzx
  set zy : ℤ := if qr then (p : ℤ) * ((b : ℤ) * b - (a : ℤ) * a) else 2 * (p : ℤ) * a * b with hzy
  refine ⟨(Dn : ℝ) ^ (c.length - 1), by positivity, ?_, ?_⟩
  · have hfold := (horner_fold zx zy Dn t ht c.reverse.tail (c.reverse.head?.getD 0, 0, 0)
      (c.reverse.head?.getD 0) (by simp)).1
    have hlen := (horner_fold zx zy Dn t ht c.reverse.tail (c.reverse.head?.getD 0, 0, 0)
      (c.reverse.head?.getD 0) (by simp)).2
    have hpoly : c.reverse.tail.foldl (fun h (x : ℤ) => h * t + (x : ℂ)) ((c.reverse.head?.getD 0 : ℤ) : ℂ)
        = polyOf c t := by
      rw [← foldl_horner_reverse c t]
      cases h : c.reverse with
      | nil => simp
      | cons x xs => simp
    simp only [List.length_tail, List.length_reverse, zero_add] at hlen
    rw [hpoly, hlen] at hfold
    have e1 : (((Dn : ℝ) ^ (c.length - 1) : ℝ) : ℂ) = (Dn : ℂ) ^ (c.length - 1) := by push_cast; ring
    rw [e1, ← hfold]
    rfl
  · have hcv : (circleValue c p q a b qr).2.2 = Dn ^ (2 * (c.length - 1)) := rfl
    rw [hcv]
    push_cast
    ring

/-! ## `bigEnough` -/

theorem normSq_toC (x y : ℤ) : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  rw [Complex.sq_norm]
  have : (x : ℂ) + (y : ℂ) * I = ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * I := by push_cast; rfl
  rw [this, normSq_add_mul_I]

theorem bigEnough_sound {v : ℤ × ℤ × ℕ} {Rn Rd : ℕ} {z : ℂ} (hv : Rep v z) (hRd : 0 < Rd)
    (hb : bigEnough v Rn Rd = true) : (Rn : ℝ) / Rd ≤ ‖z‖ := by
  obtain ⟨D, hD, hXY, hM⟩ := hv
  unfold bigEnough at hb
  have hb' := of_decide_eq_true hb
  have hbR : ((Rn * Rn * v.2.2 : ℕ) : ℝ) ≤ ((v.1 : ℝ) * v.1 + (v.2.1 : ℝ) * v.2.1) * ((Rd * Rd : ℕ) : ℝ) := by
    exact_mod_cast hb'
  have hn : (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 = D ^ 2 * ‖z‖ ^ 2 := by
    rw [← normSq_toC, hXY, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]; ring
  push_cast at hbR
  rw [hM] at hbR
  have h2 : (Rn : ℝ) ^ 2 ≤ (‖z‖ * Rd) ^ 2 := by
    have hD2 : 0 < D ^ 2 := by positivity
    have : D ^ 2 * (Rn : ℝ) ^ 2 ≤ D ^ 2 * (‖z‖ * Rd) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hD2
  have hRd' : (0 : ℝ) < Rd := by exact_mod_cast hRd
  rw [div_le_iff₀ hRd']
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).mp h2

/-! ## Geometry of the sample points -/

theorem norm_one_sub_mul_I (u : ℝ) : ‖(1 : ℂ) - u * I‖ ^ 2 = 1 + u ^ 2 := by
  rw [Complex.sq_norm]
  have : (1 : ℂ) - u * I = ((1 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, normSq_add_mul_I]; ring

theorem norm_one_add_mul_I (u : ℝ) : ‖(1 : ℂ) + u * I‖ ^ 2 = 1 + u ^ 2 := by
  rw [Complex.sq_norm]
  have : (1 : ℂ) + u * I = ((1 : ℝ) : ℂ) + ((u : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, normSq_add_mul_I]; ring

theorem norm_quarter (q : Bool) : ‖(if q then I else (1 : ℂ))‖ = 1 := by
  split_ifs <;> simp

theorem norm_tpt {ρ : ℝ} (hρ : 0 ≤ ρ) (q : Bool) (u : ℝ) : ‖tpt ρ q u‖ = ρ := by
  unfold tpt
  rw [norm_mul, norm_quarter, one_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ]
  have h1 := norm_one_sub_mul_I u
  have h2 := norm_one_add_mul_I u
  have : ‖(1 : ℂ) + u * I‖ = ‖(1 : ℂ) - u * I‖ := by
    rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + u * I)), ← Real.sqrt_sq (norm_nonneg ((1 : ℂ) - u * I)), h1, h2]
  rw [this, div_self (norm_ne_zero_iff.mpr (one_sub_mul_I_ne_zero u)), mul_one]

theorem tpt_sub (ρ : ℝ) (q : Bool) (u v : ℝ) :
    tpt ρ q u - tpt ρ q v =
      (if q then I else 1) * ((ρ : ℂ) * (2 * ((u - v : ℝ) : ℂ) * I / ((1 - u * I) * (1 - v * I)))) := by
  unfold tpt
  have hu := one_sub_mul_I_ne_zero u
  have hv := one_sub_mul_I_ne_zero v
  rw [← mul_sub, ← mul_sub]
  congr 2
  rw [div_sub_div _ _ hu hv]
  congr 1
  push_cast
  linear_combination (2 * u * v * I) * I_sq - 2 * u * v * I * I_sq

theorem norm_tpt_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (q : Bool) (u v : ℝ) :
    ‖tpt ρ q u - tpt ρ q v‖ * (‖(1 : ℂ) - u * I‖ * ‖(1 : ℂ) - v * I‖) = 2 * ρ * |u - v| := by
  rw [tpt_sub, norm_mul, norm_quarter, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ,
    norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs]
  have hu := norm_pos_iff.mpr (one_sub_mul_I_ne_zero u)
  have hv := norm_pos_iff.mpr (one_sub_mul_I_ne_zero v)
  generalize ‖(1 : ℂ) - u * I‖ = A at *
  generalize ‖(1 : ℂ) - v * I‖ = B at *
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  field_simp

theorem norm_one_sub_mul_I_mono {u₁ u : ℝ} (h0 : 0 ≤ u₁) (h : u₁ ≤ u) :
    ‖(1 : ℂ) - u₁ * I‖ ≤ ‖(1 : ℂ) - u * I‖ := by
  have h1 := norm_one_sub_mul_I u₁
  have h2 := norm_one_sub_mul_I u
  have : ‖(1 : ℂ) - u₁ * I‖ ^ 2 ≤ ‖(1 : ℂ) - u * I‖ ^ 2 := by rw [h1, h2]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- The chord bound: for `u, v ∈ [u₁, u₂]`, `0 ≤ u₁`, `|t(u) - t(v)| ≤ 2ρ(u₂ - u₁)/(1 + u₁²)`. -/
theorem norm_tpt_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (q : Bool) {u₁ u₂ u v : ℝ} (h0 : 0 ≤ u₁)
    (hu : u ∈ Icc u₁ u₂) (hv : v ∈ Icc u₁ u₂) :
    ‖tpt ρ q u - tpt ρ q v‖ ≤ 2 * ρ * (u₂ - u₁) / (1 + u₁ ^ 2) := by
  have he := norm_tpt_sub hρ q u v
  have hm1 := norm_one_sub_mul_I_mono h0 hu.1
  have hm2 := norm_one_sub_mul_I_mono h0 hv.1
  have hn1 := norm_one_sub_mul_I u₁
  have hpos : 0 < ‖(1 : ℂ) - u₁ * I‖ := norm_pos_iff.mpr (one_sub_mul_I_ne_zero u₁)
  have habs : |u - v| ≤ u₂ - u₁ := abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
  rw [le_div_iff₀ (by positivity), ← hn1]
  have hprod : ‖(1 : ℂ) - u₁ * I‖ ^ 2 ≤ ‖(1 : ℂ) - u * I‖ * ‖(1 : ℂ) - v * I‖ := by
    rw [sq]; exact mul_le_mul hm1 hm2 hpos.le (by positivity)
  calc ‖tpt ρ q u - tpt ρ q v‖ * ‖(1 : ℂ) - u₁ * I‖ ^ 2
      ≤ ‖tpt ρ q u - tpt ρ q v‖ * (‖(1 : ℂ) - u * I‖ * ‖(1 : ℂ) - v * I‖) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = 2 * ρ * |u - v| := he
    _ ≤ 2 * ρ * (u₂ - u₁) := by gcongr

/-! ## The Lipschitz constant -/

/-- `Q'(t) = Σ c_k k t^(k-1)`. -/
noncomputable def polyDeriv (c : List ℤ) (t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range c.length, ((c.getD k 0 : ℤ) : ℂ) * ((k : ℂ) * t ^ (k - 1))

theorem hasDerivAt_polyOf (c : List ℤ) (t : ℂ) : HasDerivAt (polyOf c) (polyDeriv c t) t := by
  have := HasDerivAt.sum (u := Finset.range c.length) (x := t)
    (A := fun k (y : ℂ) => ((c.getD k 0 : ℤ) : ℂ) * y ^ k)
    (fun k _ => (hasDerivAt_pow k t).const_mul (((c.getD k 0 : ℤ) : ℂ)))
  unfold polyOf polyDeriv
  convert this using 1
  ext y
  simp [Finset.sum_apply]

/-- The checker's Lipschitz constant `Σ k |c_k| ρ^(k-1)`. -/
noncomputable def lipC (c : List ℤ) (ρ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range c.length, |((c.getD k 0 : ℤ) : ℝ)| * ((k : ℝ) * ρ ^ (k - 1))

theorem norm_polyDeriv_le (c : List ℤ) {ρ : ℝ} {t : ℂ} (ht : ‖t‖ ≤ ρ) : ‖polyDeriv c t‖ ≤ lipC c ρ := by
  unfold polyDeriv lipC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]
  gcongr

theorem polyOf_lipschitz (c : List ℤ) {ρ : ℝ} {s t : ℂ} (hs : s ∈ closedBall (0 : ℂ) ρ)
    (ht : t ∈ closedBall (0 : ℂ) ρ) : ‖polyOf c t - polyOf c s‖ ≤ lipC c ρ * ‖t - s‖ :=
  (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_polyOf c x).hasDerivWithinAt)
    (fun x hx => norm_polyDeriv_le c (by simpa using hx)) hs ht

theorem foldl_zip_range' (F : ℕ → ℤ → ℕ) :
    ∀ (c : List ℤ) (s acc : ℕ), ((List.range' s c.length).zip c).foldl (fun acc kc => acc + F kc.1 kc.2) acc =
      acc + ∑ j ∈ Finset.range c.length, F (s + j) (c.getD j 0) := by
  intro c
  induction c with
  | nil => intro s acc; simp
  | cons a c ih =>
    intro s acc
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons, ih,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_assoc, add_comm (F s a)]
    congr 2
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show s + 1 + j = s + (j + 1) by ring]

theorem lipNum_eq (c : List ℤ) (P Q : ℕ) :
    lipNum c P Q = ∑ k ∈ Finset.range c.length,
      (if k = 0 then 0 else k * (c.getD k 0).natAbs * P ^ (k - 1) * Q ^ (c.length - 1 - k + 1)) := by
  unfold lipNum
  have hf : (fun (acc : ℕ) (kc : ℕ × ℤ) => if kc.1 = 0 then acc else
      acc + kc.1 * kc.2.natAbs * P ^ (kc.1 - 1) * Q ^ (c.length - 1 - kc.1 + 1)) =
      fun acc kc => acc + (fun k (x : ℤ) => if k = 0 then 0 else
        k * x.natAbs * P ^ (k - 1) * Q ^ (c.length - 1 - k + 1)) kc.1 kc.2 := by
    funext acc kc
    split_ifs <;> simp_all
  simp only
  rw [hf, List.range_eq_range']
  refine (foldl_zip_range' (fun k (x : ℤ) => if k = 0 then 0 else
    k * x.natAbs * P ^ (k - 1) * Q ^ (c.length - 1 - k + 1)) c 0 0).trans ?_
  simp

theorem lipNum_div (c : List ℤ) {rp rq : ℕ} (hrq : 0 < rq) :
    (lipNum c rp rq : ℝ) / (rq : ℝ) ^ (c.length - 1) = lipC c ((rp : ℝ) / rq) := by
  rw [lipNum_eq]
  push_cast
  rw [Finset.sum_div]
  unfold lipC
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ c.length - 1 := by simp at hk; omega
  have hq : (rq : ℝ) ≠ 0 := by exact_mod_cast hrq.ne'
  split_ifs with h0
  · subst h0; simp
  · have hpow : (rq : ℝ) ^ (c.length - 1) = (rq : ℝ) ^ (c.length - 1 - k + 1) * (rq : ℝ) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, Nat.cast_natAbs, Int.cast_abs, div_pow]
    field_simp

/-! ## Dyadic tilings -/

/-- Left and right ends `i/2^D`, `(i+1)/2^D` of a leaf `(D, i)`. -/
noncomputable def leafL (Di : ℕ × ℕ) : ℝ := (Di.2 : ℝ) / 2 ^ Di.1
noncomputable def leafR (Di : ℕ × ℕ) : ℝ := ((Di.2 : ℝ) + 1) / 2 ^ Di.1

/-- The leaves tile `[a, b]` in order. -/
def Tiles : List (ℕ × ℕ) → ℝ → ℝ → Prop
  | [], a, b => a = b
  | Di :: rest, a, b => a = leafL Di ∧ Tiles rest (leafR Di) b

theorem Tiles_append : ∀ (l1 l2 : List (ℕ × ℕ)) (a b c : ℝ), Tiles l1 a b → Tiles l2 b c → Tiles (l1 ++ l2) a c
  | [], _, _, _, _, h1, h2 => by simp only [Tiles] at h1; subst h1; simpa using h2
  | Di :: rest, l2, a, b, c, h1, h2 => ⟨h1.1, Tiles_append rest l2 _ b c h1.2 h2⟩

theorem parse_tiles : ∀ (n : ℕ) (bits : List Bool) (D i : ℕ) (l : List (ℕ × ℕ)) (r : List Bool),
    parse n bits D i = some (l, r) → Tiles l ((i : ℝ) / 2 ^ D) (((i : ℝ) + 1) / 2 ^ D)
  | 0, _, _, _, _, _, h => by simp [parse] at h
  | _ + 1, [], _, _, _, _, h => by simp [parse] at h
  | _ + 1, false :: _, D, i, l, r, h => by
    simp only [parse, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, true :: rest, D, i, l, r, h => by
    simp only [parse] at h
    split at h
    · simp at h
    · rename_i l1 r1 h1
      split at h
      · simp at h
      · rename_i l2 r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have t1 := parse_tiles n rest (D + 1) (2 * i) l1 r1 h1
        have t2 := parse_tiles n r1 (D + 1) (2 * i + 1) l2 r2 h2
        have e1 : ((2 * i : ℕ) : ℝ) / 2 ^ (D + 1) = (i : ℝ) / 2 ^ D := by
          push_cast; rw [pow_succ]; field_simp
        have e2 : ((2 * i : ℕ) : ℝ) + 1 = ((2 * i + 1 : ℕ) : ℝ) := by push_cast; ring
        have e3 : (((2 * i + 1 : ℕ) : ℝ) + 1) / 2 ^ (D + 1) = ((i : ℝ) + 1) / 2 ^ D := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [e1, e2] at t1
        rw [e3] at t2
        exact Tiles_append _ _ _ _ _ t1 t2

theorem leavesOf_tiles {N len : ℕ} {l : List (ℕ × ℕ)} (h : leavesOf N len = some l) : Tiles l 0 1 := by
  unfold leavesOf at h
  split at h
  · rename_i l' h'
    simp only [Option.some.injEq] at h
    subst h
    have := parse_tiles _ _ 0 0 l' [] h'
    simpa using this
  · simp at h

theorem leafL_nonneg (Di : ℕ × ℕ) : 0 ≤ leafL Di := by unfold leafL; positivity

theorem leafL_lt_leafR (Di : ℕ × ℕ) : leafL Di < leafR Di := by
  unfold leafL leafR; gcongr; linarith

theorem Tiles_le : ∀ (l : List (ℕ × ℕ)) (a b : ℝ), Tiles l a b → a ≤ b
  | [], a, b, h => le_of_eq h
  | Di :: rest, a, b, h => by
    have := Tiles_le rest _ _ h.2
    rw [h.1]; linarith [leafL_lt_leafR Di]

theorem Tiles_nonneg : ∀ (l : List (ℕ × ℕ)) (a b : ℝ), Tiles l a b → 0 ≤ a → 0 ≤ b
  | [], a, b, h, ha => by simp only [Tiles] at h; rwa [← h]
  | Di :: rest, a, b, h, _ => Tiles_nonneg rest _ _ h.2 (by linarith [leafL_lt_leafR Di, leafL_nonneg Di])

/-! ## Per-arc soundness of `quarterVals` -/

/-- On the arc `[u₁, u₂]` one endpoint `p` dominates: `|f(u) - f(p)| + κ ≤ |f(p)|` for all `u` in the arc. -/
def ArcGood (f : ℝ → ℂ) (u₁ u₂ κ : ℝ) : Prop :=
  ∃ p, (p = u₁ ∨ p = u₂) ∧ ∀ u ∈ Icc u₁ u₂, ‖f u - f p‖ + κ ≤ ‖f p‖

/-- Every leaf of a tiling of `[a, b]` is a good arc. -/
def TilesGood (f : ℝ → ℂ) (κ : ℝ) : List (ℕ × ℕ) → ℝ → ℝ → Prop
  | [], a, b => a = b
  | Di :: rest, a, b => a = leafL Di ∧ ArcGood f (leafL Di) (leafR Di) κ ∧ TilesGood f κ rest (leafR Di) b

theorem TilesGood_lower : ∀ (f : ℝ → ℂ) (κ : ℝ) (l : List (ℕ × ℕ)) (a b : ℝ), TilesGood f κ l a b → l ≠ [] →
    ∀ u ∈ Icc a b, κ ≤ ‖f u‖
  | _, _, [], _, _, _, hne, _, _ => absurd rfl hne
  | f, κ, Di :: rest, a, b, h, _, u, hu => by
    obtain ⟨ha, ⟨p, _, hp⟩, hrest⟩ := h
    by_cases hle : u ≤ leafR Di
    · have h1 := hp u ⟨ha ▸ hu.1, hle⟩
      have h2 := norm_sub_norm_le (f p) (f u)
      have h3 : ‖f p - f u‖ = ‖f u - f p‖ := norm_sub_rev _ _
      linarith
    · have hne : rest ≠ [] := by
        rintro rfl
        simp only [TilesGood] at hrest
        exact hle (hrest ▸ hu.2)
      exact TilesGood_lower f κ rest _ b hrest hne u ⟨le_of_lt (not_le.mp hle), hu.2⟩

theorem Rn_div_Rd (Tn Td mp mq LN rp rq d D i : ℕ) (hTd : 0 < Td) (hmq : 0 < mq) (hrq : 0 < rq) :
    ((Tn * mq * (rq ^ (d + 1) * (2 ^ (2 * D) + i * i)) + mp * Td * (rq ^ (d + 1) * (2 ^ (2 * D) + i * i)) +
        LN * 2 * rp * 2 ^ D * Td * mq : ℕ) : ℝ) / ((Td * mq * (rq ^ (d + 1) * (2 ^ (2 * D) + i * i)) : ℕ) : ℝ) =
      (Tn : ℝ) / Td + (mp : ℝ) / mq + (LN : ℝ) / (rq : ℝ) ^ d *
        (2 * ((rp : ℝ) / rq) * (leafR (D, i) - leafL (D, i)) / (1 + leafL (D, i) ^ 2)) := by
  unfold leafL leafR
  have hT : (Td : ℝ) ≠ 0 := by exact_mod_cast hTd.ne'
  have hm : (mq : ℝ) ≠ 0 := by exact_mod_cast hmq.ne'
  have hr : (rq : ℝ) ≠ 0 := by exact_mod_cast hrq.ne'
  have hE : (2 : ℝ) ^ (2 * D) + (i : ℝ) * i ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem quarterVals_sound (c : List ℤ) (rp rq Tn Td mp mq LN : ℕ) (qr : Bool)
    (hrq : 0 < rq) (hTd : 0 < Td) (hmq : 0 < mq)
    (hL : ∀ s t : ℂ, s ∈ closedBall (0 : ℂ) ((rp : ℝ) / rq) → t ∈ closedBall (0 : ℂ) ((rp : ℝ) / rq) →
      ‖polyOf c t - polyOf c s‖ ≤ (LN : ℝ) / (rq : ℝ) ^ (c.length - 1) * ‖t - s‖) :
    ∀ (ls : List (ℕ × ℕ)) (prev : ℤ × ℤ × ℕ) (vs : List (ℤ × ℤ)) (a b : ℝ),
      quarterVals c rp rq Tn Td mp mq LN qr ls prev = some vs → Tiles ls a b →
      Rep prev (polyOf c (tpt ((rp : ℝ) / rq) qr a)) →
      TilesGood (fun u => polyOf c (tpt ((rp : ℝ) / rq) qr u)) ((Tn : ℝ) / Td + (mp : ℝ) / mq) ls a b ∧
      List.Forall₂ (fun v Di => RepC (toC v) (polyOf c (tpt ((rp : ℝ) / rq) qr (leafR Di)))) vs ls := by
  set ρ : ℝ := (rp : ℝ) / rq with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set f : ℝ → ℂ := fun u => polyOf c (tpt ρ qr u) with hf
  intro ls
  induction ls with
  | nil =>
    intro prev vs a b h ht _
    simp only [quarterVals, Option.some.injEq] at h
    subst h
    exact ⟨ht, List.Forall₂.nil⟩
  | cons Di rest ih =>
    obtain ⟨D, i⟩ := Di
    intro prev vs a b h ht hprev
    obtain ⟨ha, hrest⟩ := ht
    have hv := circleValue_rep c rp rq (i + 1) (2 ^ D) qr hrq (by positivity)
    have ev : ((i + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ) = leafR (D, i) := by unfold leafR; push_cast; ring
    rw [ev] at hv
    simp only [quarterVals] at h
    split_ifs at h with hbig
    · split at h
      · simp at h
      · rename_i vs' hvs'
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hg, hfa⟩ := ih _ vs' (leafR (D, i)) b hvs' hrest hv
        refine ⟨⟨ha, ?_, hg⟩, List.Forall₂.cons ?_ hfa⟩
        · -- the arc is good
          have hRd : 0 < Td * mq * (rq ^ (c.length - 1 + 1) * (2 ^ (2 * D) + i * i)) :=
            Nat.mul_pos (Nat.mul_pos hTd hmq) (Nat.mul_pos (pow_pos hrq _) (by positivity))
          have key : ∃ p, (p = leafL (D, i) ∨ p = leafR (D, i)) ∧
              (Tn : ℝ) / Td + (mp : ℝ) / mq + (LN : ℝ) / (rq : ℝ) ^ (c.length - 1) *
                (2 * ρ * (leafR (D, i) - leafL (D, i)) / (1 + leafL (D, i) ^ 2)) ≤ ‖f p‖ := by
            rcases Bool.or_eq_true_iff.mp hbig with hb | hb
            · refine ⟨leafL (D, i), Or.inl rfl, ?_⟩
              have := bigEnough_sound (ha ▸ hprev) hRd hb
              rwa [Rn_div_Rd _ _ _ _ _ _ _ _ _ _ hTd hmq hrq] at this
            · refine ⟨leafR (D, i), Or.inr rfl, ?_⟩
              have := bigEnough_sound hv hRd hb
              rwa [Rn_div_Rd _ _ _ _ _ _ _ _ _ _ hTd hmq hrq] at this
          obtain ⟨p, hp, hpb⟩ := key
          refine ⟨p, hp, fun u hu => ?_⟩
          have hpI : p ∈ Icc (leafL (D, i)) (leafR (D, i)) := by
            rcases hp with rfl | rfl
            · exact ⟨le_rfl, (leafL_lt_leafR _).le⟩
            · exact ⟨(leafL_lt_leafR _).le, le_rfl⟩
          have hball : ∀ w, tpt ρ qr w ∈ closedBall (0 : ℂ) ρ := fun w => by
            simp [norm_tpt hρ0]
          have hl := hL _ _ (hball p) (hball u)
          have hch := norm_tpt_sub_le hρ0 qr (leafL_nonneg (D, i)) hu hpI
          have hLnn : 0 ≤ (LN : ℝ) / (rq : ℝ) ^ (c.length - 1) := by positivity
          have : ‖f u - f p‖ ≤ (LN : ℝ) / (rq : ℝ) ^ (c.length - 1) *
              (2 * ρ * (leafR (D, i) - leafL (D, i)) / (1 + leafL (D, i) ^ 2)) :=
            hl.trans (mul_le_mul_of_nonneg_left hch hLnn)
          linarith
        · exact ⟨_, hv.choose_spec.1, hv.choose_spec.2.1⟩

/-! ## Covering the circle -/

theorem polyOf_conj (c : List ℤ) (t : ℂ) : polyOf c (conj t) = conj (polyOf c t) := by
  simp [polyOf, map_sum]

theorem quarter0_point {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) (hz : ‖z‖ = ρ) :
    z.im / (ρ + z.re) ∈ Icc (0 : ℝ) 1 ∧ tpt ρ false (z.im / (ρ + z.re)) = z := by
  have hn : z.re * z.re + z.im * z.im = ρ * ρ := by
    have := Complex.sq_norm z; rw [hz, normSq_apply] at this; linarith
  have hpos : 0 < ρ + z.re := by linarith
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hpos]; nlinarith
  · set u := z.im / (ρ + z.re) with hu
    have hu' : u * (ρ + z.re) = z.im := by rw [hu]; field_simp
    unfold tpt
    simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [← mul_div_assoc, div_eq_iff (one_sub_mul_I_ne_zero u)]
    apply Complex.ext <;> simp <;> nlinarith

theorem upper_half_point {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hy : 0 ≤ z.im) (hz : ‖z‖ = ρ) :
    ∃ q u, u ∈ Icc (0 : ℝ) 1 ∧ tpt ρ q u = z := by
  by_cases hx : 0 ≤ z.re
  · exact ⟨false, _, quarter0_point hρ hx hy hz⟩
  · set z' := -I * z with hz'
    have hx' : 0 ≤ z'.re := by simp [hz']; exact hy
    have hy' : 0 ≤ z'.im := by simp [hz']; linarith
    have hn' : ‖z'‖ = ρ := by simp [hz', hz]
    obtain ⟨hu, he⟩ := quarter0_point hρ hx' hy' hn'
    refine ⟨true, _, hu, ?_⟩
    have : tpt ρ true (z'.im / (ρ + z'.re)) = I * tpt ρ false (z'.im / (ρ + z'.re)) := by
      unfold tpt; simp
    rw [this, he, hz', ← mul_assoc]
    simp

theorem sphere_cover {ρ : ℝ} (hρ : 0 < ρ) {t : ℂ} (ht : ‖t‖ = ρ) :
    ∃ q u, u ∈ Icc (0 : ℝ) 1 ∧ (tpt ρ q u = t ∨ tpt ρ q u = conj t) := by
  by_cases hy : 0 ≤ t.im
  · obtain ⟨q, u, hu, he⟩ := upper_half_point hρ hy ht
    exact ⟨q, u, hu, Or.inl he⟩
  · have hy' : 0 ≤ (conj t).im := by simp; linarith
    obtain ⟨q, u, hu, he⟩ := upper_half_point hρ hy' (by simpa using ht)
    exact ⟨q, u, hu, Or.inr he⟩

/-! ## The circle inequality from `circleOk` -/

/-- The checker's tail numerator and denominator. -/
def tailN (c : List ℤ) (leaf : Bool) (rp : ℕ) : ℕ := if leaf then 0 else rp ^ (c.length - 1 + 1)
def tailD (c : List ℤ) (leaf : Bool) (rp rq : ℕ) : ℕ := if leaf then 1 else rq ^ (c.length - 1) * (rq - rp)

/-- The closed polygon whose winding number `circleOk` computes, from the start value and the two quarter
value lists. -/
def polygon (s0 : ℤ × ℤ × ℕ) (v0 v1 : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  ((s0.1, s0.2.1) :: (v0 ++ v1)) ++
    ((((s0.1, s0.2.1) :: (v0 ++ v1)).drop 1).dropLast.reverse.map (fun xy => (xy.1, -xy.2)))

theorem circleOk_unfold {c : List ℤ} {leaf : Bool} {rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : circleOk c leaf rp rq mp mq t0 l0 t1 l1 = true) :
    ∃ ls0 ls1 v0 v1, leavesOf t0 l0 = some ls0 ∧ leavesOf t1 l1 = some ls1 ∧
      quarterVals c rp rq (tailN c leaf rp) (tailD c leaf rp rq) mp mq (lipNum c rp rq) false ls0
        (circleValue c rp rq 0 1 false) = some v0 ∧
      quarterVals c rp rq (tailN c leaf rp) (tailD c leaf rp rq) mp mq (lipNum c rp rq) true ls1
        (circleValue c rp rq 0 1 true) = some v1 ∧
      winding (polygon (circleValue c rp rq 0 1 false) v0 v1) = 1 := by
  unfold circleOk at h
  simp only at h
  split at h
  · rename_i ls0 ls1 h0 h1
    split at h
    · rename_i v0 v1 hv0 hv1
      exact ⟨ls0, ls1, v0, v1, h0, h1, hv0, hv1, by simpa [polygon] using h⟩
    · simp at h
  · simp at h

theorem tailD_pos (c : List ℤ) (leaf : Bool) {rp rq : ℕ} (h : rp < rq) : 0 < tailD c leaf rp rq := by
  unfold tailD; split_ifs
  · exact one_pos
  · exact Nat.mul_pos (pow_pos (lt_of_le_of_lt (Nat.zero_le _) h) _) (Nat.sub_pos_of_lt h)

theorem tail_real (c : List ℤ) (leaf : Bool) {rp rq : ℕ} (h : rp < rq) :
    (tailN c leaf rp : ℝ) / (tailD c leaf rp rq : ℝ) =
      if leaf then 0 else ((rp : ℝ) / rq) ^ (c.length - 1 + 1) / (1 - (rp : ℝ) / rq) := by
  unfold tailN tailD
  split_ifs
  · simp
  · exact tailConst_eq rp rq (c.length - 1) h

/-- Everything `circleOk` certifies about the two quarters, in analytic form. -/
theorem circleOk_quarters {c : List ℤ} {leaf : Bool} {rp rq mp mq t0 l0 t1 l1 : ℕ}
    (hrq : rp < rq) (hmq : 0 < mq)
    (h : circleOk c leaf rp rq mp mq t0 l0 t1 l1 = true) :
    ∃ ls0 ls1 v0 v1,
      Tiles ls0 0 1 ∧ Tiles ls1 0 1 ∧
      TilesGood (fun u => polyOf c (tpt ((rp : ℝ) / rq) false u))
        ((tailN c leaf rp : ℝ) / tailD c leaf rp rq + (mp : ℝ) / mq) ls0 0 1 ∧
      TilesGood (fun u => polyOf c (tpt ((rp : ℝ) / rq) true u))
        ((tailN c leaf rp : ℝ) / tailD c leaf rp rq + (mp : ℝ) / mq) ls1 0 1 ∧
      List.Forall₂ (fun v Di => RepC (toC v) (polyOf c (tpt ((rp : ℝ) / rq) false (leafR Di)))) v0 ls0 ∧
      List.Forall₂ (fun v Di => RepC (toC v) (polyOf c (tpt ((rp : ℝ) / rq) true (leafR Di)))) v1 ls1 ∧
      Rep (circleValue c rp rq 0 1 false) (polyOf c (tpt ((rp : ℝ) / rq) false 0)) ∧
      winding (polygon (circleValue c rp rq 0 1 false) v0 v1) = 1 := by
  obtain ⟨ls0, ls1, v0, v1, h0, h1, hv0, hv1, hw⟩ := circleOk_unfold h
  have hrq0 : 0 < rq := lt_of_le_of_lt (Nat.zero_le _) hrq
  have hL : ∀ s t : ℂ, s ∈ closedBall (0 : ℂ) ((rp : ℝ) / rq) → t ∈ closedBall (0 : ℂ) ((rp : ℝ) / rq) →
      ‖polyOf c t - polyOf c s‖ ≤ (lipNum c rp rq : ℝ) / (rq : ℝ) ^ (c.length - 1) * ‖t - s‖ := by
    intro s t hs ht
    rw [lipNum_div c hrq0]
    exact polyOf_lipschitz c hs ht
  have hstart : ∀ q, Rep (circleValue c rp rq 0 1 q) (polyOf c (tpt ((rp : ℝ) / rq) q 0)) := by
    intro q
    have := circleValue_rep c rp rq 0 1 q hrq0 one_pos
    simpa using this
  have T0 := leavesOf_tiles h0
  have T1 := leavesOf_tiles h1
  obtain ⟨g0, f0⟩ := quarterVals_sound c rp rq _ _ mp mq _ false hrq0 (tailD_pos c leaf hrq) hmq hL
    ls0 _ v0 0 1 hv0 T0 (hstart false)
  obtain ⟨g1, f1⟩ := quarterVals_sound c rp rq _ _ mp mq _ true hrq0 (tailD_pos c leaf hrq) hmq hL
    ls1 _ v1 0 1 hv1 T1 (hstart true)
  exact ⟨ls0, ls1, v0, v1, T0, T1, g0, g1, f0, f1, hstart false, hw⟩

theorem Tiles_ne_nil {l : List (ℕ × ℕ)} (h : Tiles l 0 1) : l ≠ [] := by
  rintro rfl; simp [Tiles] at h

/-- **Part (a).** A passing `circleOk` gives `T + m ≤ |Q(t)|` on the whole circle `|t| = ρ`, `ρ = rp/rq`. -/
theorem circleOk_circle {c : List ℤ} {leaf : Bool} {rp rq mp mq t0 l0 t1 l1 : ℕ}
    (hrp : 0 < rp) (hrq : rp < rq) (hmq : 0 < mq)
    (h : circleOk c leaf rp rq mp mq t0 l0 t1 l1 = true) :
    ∀ t ∈ sphere (0 : ℂ) ((rp : ℝ) / rq),
      (tailN c leaf rp : ℝ) / tailD c leaf rp rq + (mp : ℝ) / mq ≤ ‖polyOf c t‖ := by
  obtain ⟨ls0, ls1, v0, v1, T0, T1, g0, g1, -, -, -, -⟩ := circleOk_quarters hrq hmq h
  intro t ht
  have hρ : 0 < (rp : ℝ) / rq := by
    have : (0 : ℝ) < rq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hrq
    positivity
  have hn : ‖t‖ = (rp : ℝ) / rq := by simpa using ht
  obtain ⟨q, u, hu, he⟩ := sphere_cover hρ hn
  have key : (tailN c leaf rp : ℝ) / tailD c leaf rp rq + (mp : ℝ) / mq ≤
      ‖polyOf c (tpt ((rp : ℝ) / rq) q u)‖ := by
    cases q
    · exact TilesGood_lower _ _ ls0 0 1 g0 (Tiles_ne_nil T0) u hu
    · exact TilesGood_lower _ _ ls1 0 1 g1 (Tiles_ne_nil T1) u hu
  rcases he with he | he
  · rwa [he] at key
  · rwa [he, polyOf_conj, Complex.norm_conj] at key

/-- **Part (a) for a cylinder record.** A passing certified record `checkRec w false (.cert …)` gives
`0 < ρ < 1` and `ρ^(|w|+1)/(1-ρ) < |Q_w(t)|` on `|t| = ρ`, `ρ = rp/rq`. -/
theorem checkRec_cert_circle (w : List USym) {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w false (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (rp : ℝ) / rq ∧ (rp : ℝ) / rq < 1 ∧
    ∀ t ∈ sphere (0 : ℂ) ((rp : ℝ) / rq),
      ((rp : ℝ) / rq) ^ (w.length + 1) / (1 - (rp : ℝ) / rq) < ‖polyOf (theta w) t‖ := by
  simp only [checkRec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hrp⟩, hrq⟩, -⟩, hmp⟩, hmq⟩, hc⟩ := h
  have hrq0 : (0 : ℝ) < rq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hrq
  have hlt : (rp : ℝ) < rq := by exact_mod_cast hrq
  refine ⟨by positivity, (div_lt_one hrq0).mpr hlt, fun t ht => ?_⟩
  have hb := circleOk_circle hrp hrq hmq hc t ht
  rw [tail_real _ _ hrq, if_neg (by simp), theta_length, Nat.add_sub_cancel] at hb
  have hm : (0 : ℝ) < (mp : ℝ) / mq := by
    have : (0 : ℝ) < mp := by exact_mod_cast hmp
    have : (0 : ℝ) < mq := by exact_mod_cast hmq
    positivity
  linarith

/-- **Part (a) for a periodic leaf record** (`T = 0`): `Q_w = P_wC` does not vanish on `|t| = ρ`. -/
theorem checkRec_leaf_circle (w : List USym) {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w true (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (rp : ℝ) / rq ∧ (rp : ℝ) / rq < 1 ∧
    ∀ t ∈ sphere (0 : ℂ) ((rp : ℝ) / rq), 0 < ‖polyOf (theta w) t‖ := by
  simp only [checkRec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hrp⟩, hrq⟩, -⟩, hmp⟩, hmq⟩, hc⟩ := h
  have hrq0 : (0 : ℝ) < rq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hrq
  have hlt : (rp : ℝ) < rq := by exact_mod_cast hrq
  refine ⟨by positivity, (div_lt_one hrq0).mpr hlt, fun t ht => ?_⟩
  have hb := circleOk_circle hrp hrq hmq hc t ht
  rw [tail_real _ _ hrq, if_pos rfl] at hb
  have hm : (0 : ℝ) < (mp : ℝ) / mq := by
    have : (0 : ℝ) < mp := by exact_mod_cast hmp
    have : (0 : ℝ) < mq := by exact_mod_cast hmq
    positivity
  linarith

end TeapotBridge
