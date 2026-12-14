import TeapotBridge.Winding

/-!
# Part (b): a passing `circleOk` gives zero count one

On every arc of the two quarter trees one endpoint value `Q(p)` dominates: `|Q(t) - Q(p)| < |Q(p)|` (from the arc
check, `ArcCheck.lean`). So `log (Q(t)/Q(p))` is a primitive of `Q'/Q dt` along the arc, and the integral of the
logarithmic derivative over the arc has imaginary part `arg (Q(t₂)/Q(t₁))`. Over the upper half circle these add
up to the turning angle of the upper half of the checker's polygon; the lower half is the mirror image
(`Q` has real coefficients). The discrete lemma `winding_arg` turns the total into `2π · winding`, and the argument
principle of the Rouché port (`analytic_disk_argument_principle`) turns the integral into `2πi · count`.
-/

open Metric Set Filter Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate Real Interval

namespace TeapotBridge
open TeapotUpper SpectralGeometry

/-! ## The integrand -/

theorem polyDeriv_conj (c : List ℤ) (t : ℂ) : polyDeriv c (conj t) = conj (polyDeriv c t) := by
  simp [polyDeriv, map_sum]

theorem continuous_polyOf (c : List ℤ) : Continuous (polyOf c) := by unfold polyOf; fun_prop

theorem continuous_polyDeriv (c : List ℤ) : Continuous (polyDeriv c) := by unfold polyDeriv; fun_prop

theorem analyticAt_polyOf (c : List ℤ) (z : ℂ) : AnalyticAt ℂ (polyOf c) z :=
  Differentiable.analyticAt (fun t => (hasDerivAt_polyOf c t).differentiableAt) z

/-- The integrand of `∮ Q'/Q` in the angle variable. -/
noncomputable def gInt (c : List ℤ) (ρ : ℝ) (θ : ℝ) : ℂ :=
  (circleMap 0 ρ θ * I) * (polyDeriv c (circleMap 0 ρ θ) / polyOf c (circleMap 0 ρ θ))

theorem circleIntegral_eq (c : List ℤ) (ρ : ℝ) :
    (∮ z in C(0, ρ), logDeriv (polyOf c) z) = ∫ θ in (0 : ℝ)..2 * π, gInt c ρ θ := by
  unfold circleIntegral gInt
  congr 1
  funext θ
  rw [deriv_circleMap]
  beta_reduce
  rw [logDeriv_apply, (hasDerivAt_polyOf c _).deriv, smul_eq_mul]

theorem continuous_gInt {c : List ℤ} {ρ : ℝ} (hne : ∀ θ, polyOf c (circleMap 0 ρ θ) ≠ 0) :
    Continuous (gInt c ρ) := by
  unfold gInt
  have hc : Continuous (circleMap 0 ρ) := continuous_circleMap 0 ρ
  exact (hc.mul continuous_const).mul
    (((continuous_polyDeriv c).comp hc).div ((continuous_polyOf c).comp hc) hne)

/-! ## Angles of the sample points -/

/-- The angle of `t(u)` in quarter `q`: `θ = q π/2 + 2 arctan u`. -/
noncomputable def thq (q : Bool) (u : ℝ) : ℝ := (if q then π / 2 else 0) + 2 * Real.arctan u

theorem exp_arctan_mul_I (u : ℝ) :
    exp ((Real.arctan u : ℂ) * I) = (1 + u * I) / (Real.sqrt (1 + u ^ 2) : ℂ) := by
  have hs : (Real.sqrt (1 + u ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  push_cast
  field_simp

theorem exp_two_arctan_mul_I (u : ℝ) :
    exp (((2 * Real.arctan u : ℝ) : ℂ) * I) = (1 + u * I) / (1 - u * I) := by
  have hs2 : (Real.sqrt (1 + u ^ 2) : ℂ) ^ 2 = 1 + (u : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hs : (Real.sqrt (1 + u ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have e : ((2 * Real.arctan u : ℝ) : ℂ) * I = (Real.arctan u : ℂ) * I + (Real.arctan u : ℂ) * I := by
    push_cast; ring
  rw [e, exp_add, exp_arctan_mul_I, div_mul_div_comm, ← sq, ← sq, hs2,
    div_eq_div_iff (by rw [← hs2]; exact pow_ne_zero 2 hs) (one_sub_mul_I_ne_zero u)]
  linear_combination -(1 + (u : ℂ) * I) * u ^ 2 * I_sq

theorem circleMap_thq (ρ : ℝ) (q : Bool) (u : ℝ) : circleMap 0 ρ (thq q u) = tpt ρ q u := by
  rw [circleMap_zero, tpt, thq]
  cases q
  · simp only [Bool.false_eq_true, ite_false, zero_add, one_mul]
    rw [exp_two_arctan_mul_I]
  · simp only [ite_true]
    have e : (((π / 2 + 2 * Real.arctan u : ℝ)) : ℂ) * I =
        (π / 2 : ℂ) * I + ((2 * Real.arctan u : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, exp_add, exp_pi_div_two_mul_I, exp_two_arctan_mul_I]
    ring

theorem thq_mono (q : Bool) {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) : thq q u₁ ≤ thq q u₂ := by
  unfold thq
  have := Real.arctan_strictMono.monotone h
  linarith

theorem thq_inv (q : Bool) {u₁ u₂ θ : ℝ} (hθ : θ ∈ Icc (thq q u₁) (thq q u₂)) :
    ∃ u ∈ Icc u₁ u₂, θ = thq q u := by
  set off : ℝ := if q then π / 2 else 0 with hoff
  set φ := (θ - off) / 2 with hφ
  have h1 : Real.arctan u₁ ≤ φ := by
    have := hθ.1; unfold thq at this; rw [← hoff] at this; rw [hφ]; linarith
  have h2 : φ ≤ Real.arctan u₂ := by
    have := hθ.2; unfold thq at this; rw [← hoff] at this; rw [hφ]; linarith
  have hlo : -(π / 2) < φ := lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) h1
  have hhi : φ < π / 2 := lt_of_le_of_lt h2 (Real.arctan_lt_pi_div_two _)
  have ha : Real.arctan (Real.tan φ) = φ := Real.arctan_tan hlo hhi
  refine ⟨Real.tan φ, ⟨?_, ?_⟩, ?_⟩
  · rw [← Real.arctan_strictMono.le_iff_le, ha]; exact h1
  · rw [← Real.arctan_strictMono.le_iff_le, ha]; exact h2
  · unfold thq; rw [← hoff, ha, hφ]; ring

theorem thq_zero (q : Bool) : thq q 0 = if q then π / 2 else 0 := by simp [thq]

theorem thq_one (q : Bool) : thq q 1 = (if q then π / 2 else 0) + π / 2 := by
  simp only [thq, Real.arctan_one]; ring

/-! ## Slit-plane arithmetic -/

theorem slit_inv {x : ℂ} (h : x ∈ slitPlane) : x⁻¹ ∈ slitPlane ∧ arg x⁻¹ = -arg x := by
  have h' := mem_slitPlane_iff_arg.mp h
  have ha : arg x⁻¹ = -arg x := by rw [arg_inv, if_neg h'.1]
  refine ⟨mem_slitPlane_iff_arg.mpr ⟨?_, inv_ne_zero h'.2⟩, ha⟩
  rw [ha]
  intro hpi
  have := neg_pi_lt_arg x
  linarith

theorem slit_conj {x : ℂ} (h : x ∈ slitPlane) : conj x ∈ slitPlane ∧ arg (conj x) = -arg x := by
  have h' := mem_slitPlane_iff_arg.mp h
  have ha : arg (conj x) = -arg x := by rw [arg_conj, if_neg h'.1]
  refine ⟨mem_slitPlane_iff_arg.mpr ⟨?_, by simpa using h'.2⟩, ha⟩
  rw [ha]
  intro hpi
  have := neg_pi_lt_arg x
  linarith

theorem slit_real_mul {x : ℂ} {D : ℝ} (hD : 0 < D) (h : x ∈ slitPlane) :
    (D : ℂ) * x ∈ slitPlane ∧ arg ((D : ℂ) * x) = arg x := by
  have h' := mem_slitPlane_iff_arg.mp h
  have ha := arg_real_mul x hD
  refine ⟨mem_slitPlane_iff_arg.mpr ⟨by rw [ha]; exact h'.1, mul_ne_zero (by exact_mod_cast hD.ne') h'.2⟩, ha⟩

theorem RepC_ratio {w₀ w₁ z₀ z₁ : ℂ} (h₀ : RepC w₀ z₀) (h₁ : RepC w₁ z₁) (h : z₁ / z₀ ∈ slitPlane) :
    w₁ / w₀ ∈ slitPlane ∧ arg (w₁ / w₀) = arg (z₁ / z₀) := by
  obtain ⟨D₀, hD₀, rfl⟩ := h₀
  obtain ⟨D₁, hD₁, rfl⟩ := h₁
  have e : (D₁ : ℂ) * z₁ / ((D₀ : ℂ) * z₀) = ((D₁ / D₀ : ℝ) : ℂ) * (z₁ / z₀) := by
    have : (D₀ : ℂ) ≠ 0 := by exact_mod_cast hD₀.ne'
    push_cast; field_simp
  rw [e]
  exact slit_real_mul (div_pos hD₁ hD₀) h

/-! ## One arc -/

theorem arc_integral {c : List ℤ} {ρ κ u₁ u₂ : ℝ} {q : Bool} (hκ : 0 < κ) (h12 : u₁ ≤ u₂)
    (hne : ∀ θ, polyOf c (circleMap 0 ρ θ) ≠ 0)
    (hA : ArcGood (fun u => polyOf c (tpt ρ q u)) u₁ u₂ κ) :
    (∫ θ in thq q u₁..thq q u₂, gInt c ρ θ).im =
        arg (polyOf c (tpt ρ q u₂) / polyOf c (tpt ρ q u₁)) ∧
      polyOf c (tpt ρ q u₂) / polyOf c (tpt ρ q u₁) ∈ slitPlane := by
  obtain ⟨p, hp, hgood⟩ := hA
  set f : ℝ → ℂ := fun u => polyOf c (tpt ρ q u) with hf
  have hpI : p ∈ Icc u₁ u₂ := by rcases hp with rfl | rfl <;> simp [h12]
  have hfp0 : 0 < ‖f p‖ := by have := hgood p hpI; simp at this; linarith
  have hfp : f p ≠ 0 := norm_pos_iff.mp hfp0
  have hslit : ∀ u ∈ Icc u₁ u₂, f u / f p ∈ slitPlane := by
    intro u hu
    apply ball_one_subset_slitPlane
    rw [mem_ball_iff_norm, div_sub_one hfp, norm_div, div_lt_one hfp0]
    have := hgood u hu; linarith
  have hθle : thq q u₁ ≤ thq q u₂ := thq_mono q h12
  set F : ℝ → ℂ := fun θ => log (polyOf c (circleMap 0 ρ θ) / f p) with hF
  have hderiv : ∀ θ ∈ uIcc (thq q u₁) (thq q u₂), HasDerivAt F (gInt c ρ θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hθle] at hθ
    obtain ⟨u, hu, rfl⟩ := thq_inv q hθ
    have hs : polyOf c (circleMap 0 ρ (thq q u)) / f p ∈ slitPlane := by
      rw [circleMap_thq]; exact hslit u hu
    have hQ0 : polyOf c (circleMap 0 ρ (thq q u)) ≠ 0 := hne _
    have h1 : HasDerivAt (fun θ => polyOf c (circleMap 0 ρ θ))
        (polyDeriv c (circleMap 0 ρ (thq q u)) * (circleMap 0 ρ (thq q u) * I)) (thq q u) :=
      (hasDerivAt_polyOf c _).comp (thq q u) (hasDerivAt_circleMap 0 ρ (thq q u))
    have h2 := (h1.div_const (f p)).clog_real hs
    convert h2 using 1
    unfold gInt
    field_simp
  have hint : IntervalIntegrable (gInt c ρ) volume (thq q u₁) (thq q u₂) :=
    (continuous_gInt hne).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [hF, circleMap_thq, sub_im, log_im]
  change arg (f u₂ / f p) - arg (f u₁ / f p) = arg (f u₂ / f u₁) ∧ f u₂ / f u₁ ∈ slitPlane
  rcases hp with rfl | rfl
  · rw [div_self hfp, arg_one, sub_zero]
    exact ⟨rfl, hslit u₂ ⟨h12, le_rfl⟩⟩
  · have hs1 := hslit u₁ ⟨le_rfl, h12⟩
    obtain ⟨hinv, harg⟩ := slit_inv hs1
    rw [inv_div] at hinv harg
    rw [div_self hfp, arg_one, zero_sub, harg]
    exact ⟨rfl, hinv⟩

/-! ## A whole quarter -/

theorem tiles_integral {c : List ℤ} {ρ κ : ℝ} {q : Bool} (hκ : 0 < κ)
    (hne : ∀ θ, polyOf c (circleMap 0 ρ θ) ≠ 0) :
    ∀ (ls : List (ℕ × ℕ)) (a b : ℝ), TilesGood (fun u => polyOf c (tpt ρ q u)) κ ls a b →
      ∀ (vs : List (ℤ × ℤ)) (z₀ : ℂ),
        List.Forall₂ (fun v Di => RepC (toC v) (polyOf c (tpt ρ q (leafR Di)))) vs ls →
        RepC z₀ (polyOf c (tpt ρ q a)) →
        (∫ θ in thq q a..thq q b, gInt c ρ θ).im = pathSum (fun x y => arg (y / x)) (z₀ :: vs.map toC) ∧
        EdgesOk (fun x y => y / x ∈ slitPlane) (z₀ :: vs.map toC) := by
  intro ls
  induction ls with
  | nil =>
    intro a b hg vs z₀ hvs _
    simp only [TilesGood] at hg
    subst hg
    cases hvs
    simp [pathSum, EdgesOk]
  | cons Di rest ih =>
    intro a b hg vs z₀ hvs hz₀
    obtain ⟨ha, hA, hrest⟩ := hg
    cases hvs with
    | cons hv hvs' =>
      rename_i v vs'
      obtain ⟨hI, hE⟩ := ih (leafR Di) b hrest vs' (toC v) hvs' hv
      have hint : ∀ x y, IntervalIntegrable (gInt c ρ) volume x y :=
        fun x y => (continuous_gInt hne).intervalIntegrable _ _
      have harc := arc_integral hκ (leafL_lt_leafR Di).le hne hA
      rw [← ha] at harc
      obtain ⟨hslit, harg⟩ := RepC_ratio hz₀ hv harc.2
      rw [← integral_add_adjacent_intervals (hint _ (thq q (leafR Di))) (hint _ _), add_im, harc.1, hI]
      simp only [List.map_cons, pathSum, EdgesOk]
      exact ⟨by rw [harg], hslit, hE⟩

/-! ## The mirror half -/

theorem circleMap_two_pi_sub (ρ s : ℝ) : circleMap 0 ρ (2 * π - s) = conj (circleMap 0 ρ s) := by
  rw [circleMap_zero, circleMap_zero, map_mul, conj_ofReal, ← exp_conj]
  congr 1
  have e : ((2 * π - s : ℝ) : ℂ) * I = 2 * π * I + conj ((s : ℂ) * I) := by
    simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring
  rw [e, exp_add, exp_two_pi_mul_I, one_mul]

theorem gInt_two_pi_sub (c : List ℤ) (ρ s : ℝ) : gInt c ρ (2 * π - s) = -conj (gInt c ρ s) := by
  unfold gInt
  rw [circleMap_two_pi_sub, polyDeriv_conj, polyOf_conj]
  simp only [map_mul, map_div₀, conj_I]
  ring

theorem integral_lower_half_im (c : List ℤ) (ρ : ℝ) :
    (∫ θ in π..2 * π, gInt c ρ θ).im = (∫ θ in (0 : ℝ)..π, gInt c ρ θ).im := by
  have h := integral_comp_sub_left (f := gInt c ρ) (a := 0) (b := π) (2 * π)
  rw [show 2 * π - π = π by ring, sub_zero] at h
  rw [← h]
  simp only [gInt_two_pi_sub]
  rw [intervalIntegral.integral_neg, integral_of_le Real.pi_pos.le, integral_of_le Real.pi_pos.le,
    integral_conj]
  simp

/-! ## Assembly -/

theorem Forall₂_last {c : List ℤ} {ρ : ℝ} {q : Bool} :
    ∀ (ls : List (ℕ × ℕ)) (vs : List (ℤ × ℤ)) (a b : ℝ), Tiles ls a b → ls ≠ [] →
      List.Forall₂ (fun v Di => RepC (toC v) (polyOf c (tpt ρ q (leafR Di)))) vs ls →
      ∃ vs' y, vs = vs' ++ [y] ∧ RepC (toC y) (polyOf c (tpt ρ q b))
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | Di :: rest, vs, a, b, ht, _, hf => by
    cases hf with
    | cons hv hf' =>
      rename_i v vs''
      by_cases hr : rest = []
      · subst hr
        cases hf'
        have hb : leafR Di = b := ht.2
        exact ⟨[], v, rfl, hb ▸ hv⟩
      · obtain ⟨w, y, hw, hy⟩ := Forall₂_last rest vs'' (leafR Di) b ht.2 hr hf'
        exact ⟨v :: w, y, by rw [hw]; rfl, hy⟩

theorem tpt_false_zero (ρ : ℝ) : tpt ρ false 0 = ρ := by simp [tpt]

theorem tpt_false_one (ρ : ℝ) : tpt ρ false 1 = tpt ρ true 0 := by
  have h : (1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have e : ((1 : ℂ) + I) / (1 - I) = I := by
    rw [div_eq_iff h]; linear_combination I_sq
  simp only [tpt, Bool.false_eq_true, ite_false, ite_true, one_mul, ofReal_one, ofReal_zero, zero_mul,
    add_zero, sub_zero, div_one, mul_one]
  rw [e]; ring

theorem tpt_true_one (ρ : ℝ) : tpt ρ true 1 = -(ρ : ℂ) := by
  have h : (1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have e : ((1 : ℂ) + I) / (1 - I) = I := by
    rw [div_eq_iff h]; linear_combination I_sq
  simp only [tpt, ite_true, ofReal_one, one_mul]
  rw [e]
  linear_combination (ρ : ℂ) * I_sq

theorem RepC_real {c : List ℤ} {z t : ℂ} (h : RepC z (polyOf c t)) (ht : conj t = t) : conj z = z := by
  obtain ⟨D, _, rfl⟩ := h
  rw [map_mul, conj_ofReal, ← polyOf_conj, ht]

theorem toC_cj (x : ℤ × ℤ) : toC (x.1, -x.2) = conj (toC x) := by
  simp [toC, map_add, map_mul, conj_I]

theorem Rep_RepC {v : ℤ × ℤ × ℕ} {z : ℂ} (h : Rep v z) : RepC (toC (v.1, v.2.1)) z := by
  obtain ⟨D, hD, he, _⟩ := h
  exact ⟨D, hD, he⟩

theorem arg_conj_edge {a b : ℂ} (h : b / a ∈ slitPlane) :
    conj a / conj b ∈ slitPlane ∧ arg (conj a / conj b) = arg (b / a) := by
  obtain ⟨hi, hai⟩ := slit_inv h
  obtain ⟨hc, hac⟩ := slit_conj hi
  rw [inv_div] at hi hai
  rw [inv_div, map_div₀] at hc hac
  exact ⟨hc, by rw [hac, hai, neg_neg]⟩

theorem pathSum_congr_edges {U : List ℂ} (h : EdgesOk (fun x y => y / x ∈ slitPlane) U) :
    EdgesOk (fun a b => (fun x y => y / x ∈ slitPlane) (conj b) (conj a)) U := by
  induction U with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b rest =>
      exact ⟨(arg_conj_edge h.1).1, ih h.2⟩

/-- **Part (b).** A passing `circleOk` (every arc check and winding number `1` of the polygon) gives zero count
one for `Q = polyOf c` in `|t| < ρ`, `ρ = rp/rq`. -/
theorem circleOk_count {c : List ℤ} {leaf : Bool} {rp rq mp mq t0 l0 t1 l1 : ℕ}
    (hrp : 0 < rp) (hrq : rp < rq) (hmp : 0 < mp) (hmq : 0 < mq)
    (h : circleOk c leaf rp rq mp mq t0 l0 t1 l1 = true) :
    analyticDiskZeroCount (polyOf c) 0 ((rp : ℝ) / rq) = 1 := by
  set ρ : ℝ := (rp : ℝ) / rq with hρdef
  have hrq0 : (0 : ℝ) < rq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hrq
  have hρ : 0 < ρ := by have : (0 : ℝ) < rp := by exact_mod_cast hrp
                        positivity
  set κ : ℝ := (tailN c leaf rp : ℝ) / tailD c leaf rp rq + (mp : ℝ) / mq with hκdef
  have hκ : 0 < κ := by
    have : (0 : ℝ) < mp := by exact_mod_cast hmp
    have : (0 : ℝ) < mq := by exact_mod_cast hmq
    have : (0 : ℝ) < (mp : ℝ) / mq := by positivity
    have : (0 : ℝ) ≤ (tailN c leaf rp : ℝ) / tailD c leaf rp rq := by positivity
    linarith
  have hcirc := circleOk_circle hrp hrq hmq h
  have hsph : ∀ t ∈ sphere (0 : ℂ) ρ, polyOf c t ≠ 0 := fun t ht =>
    norm_pos_iff.mp (lt_of_lt_of_le hκ (hcirc t ht))
  have hne : ∀ θ, polyOf c (circleMap 0 ρ θ) ≠ 0 := fun θ => hsph _ (circleMap_mem_sphere 0 hρ.le θ)
  obtain ⟨ls0, ls1, v0, v1, T0, T1, g0, g1, f0, f1, hs0, hw⟩ := circleOk_quarters hrq hmq h
  set s0 := circleValue c rp rq 0 1 false with hs0def
  set s0' : ℤ × ℤ := (s0.1, s0.2.1) with hs0'
  have hz0 : RepC (toC s0') (polyOf c (tpt ρ false 0)) := Rep_RepC hs0
  obtain ⟨I0, E0⟩ := tiles_integral hκ hne ls0 0 1 g0 v0 _ f0 hz0
  obtain ⟨v0', y, rfl, hy⟩ := Forall₂_last ls0 v0 0 1 T0 (Tiles_ne_nil T0) f0
  have hy' : RepC (toC y) (polyOf c (tpt ρ true 0)) := by rwa [← tpt_false_one]
  obtain ⟨I1, E1⟩ := tiles_integral hκ hne ls1 0 1 g1 v1 _ f1 hy'
  obtain ⟨v1', w, rfl, hwr⟩ := Forall₂_last ls1 v1 0 1 T1 (Tiles_ne_nil T1) f1
  rw [thq_zero, thq_one] at I0 I1
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at I0 I1
  rw [show π / 2 + π / 2 = π by ring] at I1
  -- the upper half
  set argC : ℂ → ℂ → ℝ := fun x y => arg (y / x) with hargC
  set slitC : ℂ → ℂ → Prop := fun x y => y / x ∈ slitPlane with hslitC
  set U : List ℂ := toC s0' :: (v0' ++ [y] ++ (v1' ++ [w])).map toC with hU
  have hUsplit : U = (toC s0' :: v0'.map toC) ++ toC y :: (v1' ++ [w]).map toC := by simp [hU]
  have hUfirst : (toC s0' :: v0'.map toC) ++ [toC y] = toC s0' :: (v0' ++ [y]).map toC := by simp
  have hint : ∀ x z, IntervalIntegrable (gInt c ρ) volume x z :=
    fun x z => (continuous_gInt hne).intervalIntegrable _ _
  have hupper : (∫ θ in (0 : ℝ)..π, gInt c ρ θ).im = pathSum argC U := by
    rw [← integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) π), add_im, I0, I1,
      hUsplit, pathSum_append, hUfirst]
  have hEU : EdgesOk slitC U := by
    rw [hUsplit]
    exact EdgesOk_append _ _ _ _ (by rw [hUfirst]; exact E0) E1
  -- the whole circle
  have hfull : (∫ θ in (0 : ℝ)..2 * π, gInt c ρ θ).im = 2 * pathSum argC U := by
    rw [← integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π)), add_im,
      integral_lower_half_im, hupper]
    ring
  -- the argument principle
  have hAP := analytic_disk_argument_principle hρ (fun z _ => analyticAt_polyOf c z) hsph
  rw [circleIntegral_eq] at hAP
  have hAPim := congrArg Complex.im hAP
  rw [hfull] at hAPim
  simp only [mul_im, natCast_re, natCast_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat] at hAPim
  -- the polygon
  set M : List (ℤ × ℤ) := v0' ++ [y] ++ v1' with hM
  have hpoly : polygon s0 (v0' ++ [y]) (v1' ++ [w]) = s0' :: (M ++ [w] ++ M.reverse.map (fun xy => (xy.1, -xy.2))) := by
    have e : v0' ++ [y] ++ (v1' ++ [w]) = M ++ [w] := by simp [hM]
    simp only [polygon, e, List.drop_succ_cons, List.drop_zero, List.dropLast_concat, List.cons_append]
    rfl
  rw [hpoly] at hw
  have hreal0 : conj (toC s0') = toC s0' := RepC_real hz0 (by rw [tpt_false_zero]; simp)
  have hrealw : conj (toC w) = toC w := RepC_real hwr (by rw [tpt_true_one]; simp)
  have hUM : U = toC s0' :: (M.map toC ++ [toC w]) := by simp [hU, hM]
  have hlow : (w :: (M.reverse.map (fun xy => (xy.1, -xy.2)) ++ [s0'])).map toC = (U.reverse).map conj := by
    rw [hUM]
    simp [List.map_reverse, toC_cj, hreal0, hrealw, Function.comp_def]
  set argZ : ℤ × ℤ → ℤ × ℤ → ℝ := fun a b => arg (toC b / toC a) with hargZ
  have hpath : s0' :: (M ++ [w] ++ M.reverse.map (fun xy => (xy.1, -xy.2))) ++ [s0'] =
      (s0' :: M) ++ w :: (M.reverse.map (fun xy => (xy.1, -xy.2)) ++ [s0']) := by simp
  have hfirst : ((s0' :: M) ++ [w]).map toC = U := by rw [hUM]; simp
  have hrevsum : pathSum argC ((U.reverse).map conj) = pathSum argC U := by
    rw [pathSum_map, pathSum_reverse]
    exact pathSum_congr slitC (fun a b hab => (arg_conj_edge hab).2) U hEU
  have hsum : pathSum argZ (s0' :: (M ++ [w] ++ M.reverse.map (fun xy => (xy.1, -xy.2))) ++ [s0']) =
      2 * pathSum argC U := by
    rw [hpath, pathSum_append]
    have e1 : pathSum argZ ((s0' :: M) ++ [w]) = pathSum argC U := by
      rw [← hfirst, pathSum_map]
    have e2 : pathSum argZ (w :: (M.reverse.map (fun xy => (xy.1, -xy.2)) ++ [s0'])) = pathSum argC U := by
      rw [← hrevsum, ← hlow, pathSum_map]
    rw [e1, e2]; ring
  have hok : EdgesOk (fun a b => toC b / toC a ∈ slitPlane)
      (s0' :: (M ++ [w] ++ M.reverse.map (fun xy => (xy.1, -xy.2))) ++ [s0']) := by
    rw [hpath]
    refine EdgesOk_append _ _ _ _ ?_ ?_
    · have := (EdgesOk_map slitC toC _).mp (hfirst ▸ hEU)
      exact this
    · have hr : EdgesOk slitC ((U.reverse).map conj) := by
        rw [EdgesOk_map]
        exact EdgesOk_reverse _ U ((pathSum_congr_edges hEU))
      rw [← hlow] at hr
      exact (EdgesOk_map slitC toC _).mp hr
  have hwa := winding_arg s0' (M ++ [w] ++ M.reverse.map (fun xy => (xy.1, -xy.2))) hok
  rw [hsum, hw] at hwa
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hcount : (analyticDiskZeroCount (polyOf c) 0 ρ : ℝ) = 1 := by
    have : (analyticDiskZeroCount (polyOf c) 0 ρ : ℝ) * (2 * π) = 2 * π := by
      push_cast at hwa; linarith
    nlinarith
  exact_mod_cast hcount

end TeapotBridge
