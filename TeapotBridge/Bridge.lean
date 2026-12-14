import RouchePort
import TeapotBridge.UpperCore

/-!
# The Teapot bridge: a passing circle inequality gives exactly one zero of `D_K`

`TeapotBridge.UpperCore` is a verbatim copy of `TeapotUpperCore.lean` (lane L1-teapot, SHA-256
d6433920eb226f63e1e2fe557cbebe869eb1823b9c49ccbee5c8d770108ebc3e). We use its `USym` letters and its
coefficient list `TeapotUpper.theta w` (the kneading coefficients `θ_0, ..., θ_|w|` of the word `w`), which is the
coefficient list the checker `checkRec` evaluates on the circle.

Paper (teapot-v3, Section 3): for `K ∈ [w]`, `D_K = Q_w + t^(d+1) E_K` with `|E_K| ≤ 1/(1-|t|)`, so
`|D_K - Q_w| ≤ T_w(ρ) = ρ^(d+1)/(1-ρ)` on `|t| = ρ`. If `|Q_w| > T_w(ρ)` on the circle and `Q_w` has exactly one zero
(with multiplicity) in `|t| < ρ`, then Rouché gives exactly one zero of `D_K` there, and it is simple.

What this file proves (no `sorry`):
* `analyticOnNhd_powSum`: a power series with coefficients of norm `≤ 1` is analytic on the open unit disc, hence
  on a neighbourhood of every closed disc of radius `ρ < 1` (`analyticOnNhd_powSum_closedBall`).
* `norm_powSum_sub_trunc_le`: the tail bound `‖D - Q_d‖ ≤ ‖t‖^(d+1)/(1-‖t‖)`.
* `bridge_abstract`: circle inequality + zero count one of the truncation ⇒ exactly one zero, of order one.
* `cylinder_bridge`: the same for `D_K`, `K` any letter sequence that begins with `w`, `Q = Q_w` from `theta w`.
* `leaf_bridge`: the periodic leaf `wC`, `D_wC = P_wC/(1-t^n)`, `T = 0`.
* `periodic_in_cylinder_bridge`: a periodic word `w'C` inside the cylinder `[w]` (`w <+: w'`), with `D_{w'C}`
  identified with its `±1` power series by `powSum_periodic`.
* `tailConst_eq`: the checker's integer tail constant `rp^(d+1)/(rq^d (rq-rp))` equals `ρ^(d+1)/(1-ρ)`.

The hypothesis "`Q` has zero count one in the disc" is what the checker's winding-number test is meant to certify; the
step from the finite arc inequalities and the polygon winding number to this count (arc and chord geometry, argument
principle for the polygon) is NOT formalised here.
-/

open Metric Set Filter SpectralGeometry
open scoped NNReal ENNReal Topology

namespace TeapotBridge

/-! ## Power series with coefficients bounded by one -/

/-- `powSum a t = ∑ a_k t^k`. -/
noncomputable def powSum (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑' k, a k * t ^ k

/-- The truncation `∑_{k ≤ d} a_k t^k`. -/
noncomputable def trunc (a : ℕ → ℂ) (d : ℕ) (t : ℂ) : ℂ := ∑ k ∈ Finset.range (d + 1), a k * t ^ k

theorem summable_powSum {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun k => a k * t ^ k) := by
  refine Summable.of_norm_bounded (g := fun k => ‖t‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) ht) ?_
  intro k
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha k)

theorem one_le_radius {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt (fun r hr => ?_)
  refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_bound 1 (fun n => ?_)
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hr1 : r < 1 := ENNReal.coe_lt_one_iff.mp hr
  have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1.le
  calc ‖a n‖ * (r : ℝ) ^ n ≤ 1 * 1 :=
        mul_le_mul (ha n) (pow_le_one₀ r.2 hr1') (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem powSum_eq_ofScalarsSum (a : ℕ → ℂ) :
    powSum a = FormalMultilinearSeries.ofScalarsSum (E := ℂ) a := by
  funext t
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp [powSum, smul_eq_mul]

/-- A power series with coefficients of norm at most one is analytic on the open unit disc. -/
theorem analyticOnNhd_powSum {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    AnalyticOnNhd ℂ (powSum a) (ball (0 : ℂ) 1) := by
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
    lt_of_lt_of_le zero_lt_one (one_le_radius ha)
  have h := (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall hpos
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    rw [Metric.mem_eball]
    refine lt_of_lt_of_le ?_ (one_le_radius ha)
    rw [edist_dist]
    calc ENNReal.ofReal (dist z 0) < ENNReal.ofReal 1 :=
          (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (mem_ball.mp hz)
      _ = 1 := ENNReal.ofReal_one
  rw [powSum_eq_ofScalarsSum]
  exact h.analyticAt_of_mem hz'

/-- For `ρ < 1`, `D` is analytic on a neighbourhood of the closed disc of radius `ρ` (the open unit disc is such a
neighbourhood). -/
theorem analyticOnNhd_powSum_closedBall {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) {ρ : ℝ} (hρ1 : ρ < 1) :
    AnalyticOnNhd ℂ (powSum a) (closedBall (0 : ℂ) ρ) :=
  (analyticOnNhd_powSum ha).mono (closedBall_subset_ball hρ1)

theorem analyticAt_trunc (a : ℕ → ℂ) (d : ℕ) (z : ℂ) : AnalyticAt ℂ (trunc a d) z := by
  unfold trunc
  induction (d + 1) with
  | zero => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (analyticAt_const.mul (analyticAt_id.pow n))

/-- The tail bound `(eq:tail)` of the paper: `‖D(t) - Q_d(t)‖ ≤ ‖t‖^(d+1)/(1-‖t‖)` for `‖t‖ < 1`. -/
theorem norm_powSum_sub_trunc_le {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) (d : ℕ) :
    ‖powSum a t - trunc a d t‖ ≤ ‖t‖ ^ (d + 1) / (1 - ‖t‖) := by
  have hs := summable_powSum ha ht
  have hsplit := hs.sum_add_tsum_nat_add (d + 1)
  rw [powSum, trunc, ← hsplit, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖t‖ ^ (d + 1) * ‖t‖ ^ k) (‖t‖ ^ (d + 1) * (1 - ‖t‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) ht).mul_left _
  rw [div_eq_mul_inv]
  refine tsum_of_norm_bounded hg (fun k => ?_)
  rw [norm_mul, norm_pow, pow_add, mul_comm (‖t‖ ^ k)]
  exact mul_le_of_le_one_left (by positivity) (ha _)

/-! ## Zero count one means exactly one zero, and it is simple -/

theorem unique_simple_zero_of_count_one {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 ρ)) (hb : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0)
    (h1 : analyticDiskZeroCount f 0 ρ = 1) :
    (∃! z, z ∈ ball (0 : ℂ) ρ ∧ f z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, f z = 0 → analyticOrderAt f z = 1 := by
  classical
  have hpos : ∀ z ∈ analyticDiskZeroSet f 0 ρ,
      1 ≤ (MeromorphicOn.divisor f (closedBall 0 ρ) z).toNat := by
    intro z hz
    have hz' := (mem_analyticDiskZeroSet_iff hρ hf hb).mp hz
    have ho := analyticDisk_divisor_order hρ hf hb (ball_subset_closedBall hz'.1)
    have hne : analyticOrderAt f z ≠ 0 :=
      (hf z (ball_subset_closedBall hz'.1)).analyticOrderAt_ne_zero.mpr hz'.2
    rw [ho] at hne
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne)
  have hsum : ∑ z ∈ analyticDiskZeroSet f 0 ρ,
      (MeromorphicOn.divisor f (closedBall 0 ρ) z).toNat = 1 := h1
  have hcard : (analyticDiskZeroSet f 0 ρ).card ≤ 1 := by
    calc (analyticDiskZeroSet f 0 ρ).card = ∑ _z ∈ analyticDiskZeroSet f 0 ρ, 1 :=
          Finset.card_eq_sum_ones _
      _ ≤ ∑ z ∈ analyticDiskZeroSet f 0 ρ, (MeromorphicOn.divisor f (closedBall 0 ρ) z).toNat :=
          Finset.sum_le_sum hpos
      _ = 1 := hsum
  have hne : (analyticDiskZeroSet f 0 ρ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
  have hm0 : (MeromorphicOn.divisor f (closedBall 0 ρ) z0).toNat = 1 := by
    rw [hz0, Finset.sum_singleton] at hsum
    exact hsum
  have hmem : ∀ z, (z ∈ ball (0 : ℂ) ρ ∧ f z = 0) ↔ z = z0 := by
    intro z
    rw [← mem_analyticDiskZeroSet_iff hρ hf hb, hz0, Finset.mem_singleton]
  refine ⟨⟨z0, (hmem z0).mpr rfl, fun z hz => (hmem z).mp hz⟩, ?_⟩
  intro z hz hfz
  have hzz : z = z0 := (hmem z).mp ⟨hz, hfz⟩
  subst hzz
  rw [analyticDisk_divisor_order hρ hf hb (ball_subset_closedBall hz), hm0]
  rfl

/-! ## The abstract bridge -/

/-- Bridge, abstract form. `a` are the coefficients of `D` (norm at most one), `Q = trunc a d` its truncation. If
`ρ^(d+1)/(1-ρ) < |Q|` on `|t| = ρ` and `Q` has zero count one in `|t| < ρ`, then `D` has zero count one there, and
so exactly one zero in `|t| < ρ`, of analytic order one. -/
theorem bridge_abstract {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) {d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcirc : ∀ t ∈ sphere (0 : ℂ) ρ, ρ ^ (d + 1) / (1 - ρ) < ‖trunc a d t‖)
    (hcount : analyticDiskZeroCount (trunc a d) 0 ρ = 1) :
    analyticDiskZeroCount (powSum a) 0 ρ = 1 ∧
    (∃! z, z ∈ ball (0 : ℂ) ρ ∧ powSum a z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, powSum a z = 0 → analyticOrderAt (powSum a) z = 1 := by
  have hQ : AnalyticOnNhd ℂ (trunc a d) (closedBall 0 ρ) := fun z _ => analyticAt_trunc a d z
  have hD := analyticOnNhd_powSum_closedBall ha hρ1
  have herr : ∀ t ∈ sphere (0 : ℂ) ρ, ‖powSum a t - trunc a d t‖ < ‖trunc a d t‖ := by
    intro t ht
    have hn : ‖t‖ = ρ := by simpa using ht
    have hb := norm_powSum_sub_trunc_le ha (hn ▸ hρ1 : ‖t‖ < 1) d
    rw [hn] at hb
    exact lt_of_le_of_lt hb (hcirc t ht)
  have hc : analyticDiskZeroCount (powSum a) 0 ρ = 1 := by
    rw [analytic_disk_rouche hρ0 hQ hD herr, hcount]
  exact ⟨hc, unique_simple_zero_of_count_one hρ0 hD (rouche_boundary_nonzero herr).2 hc⟩

/-! ## Kneading sequences and the checker's coefficient list -/

open TeapotUpper

/-- `θ_k` of a letter sequence `K` (`K 0` is the first letter `K_1`): `θ_0 = 1`, `θ_(k+1) = -θ_k` if the letter is
`R`, else `θ_k`. The same recursion as `TeapotUpper.theta`. -/
def thetaSeq (K : ℕ → USym) : ℕ → ℤ
  | 0 => 1
  | k + 1 => if K k = USym.R then -thetaSeq K k else thetaSeq K k

theorem thetaSeq_pm (K : ℕ → USym) (k : ℕ) : thetaSeq K k = 1 ∨ thetaSeq K k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [thetaSeq]
    split_ifs <;> rcases ih with h | h <;> simp [h]

theorem norm_thetaSeq (K : ℕ → USym) (k : ℕ) : ‖(thetaSeq K k : ℂ)‖ ≤ 1 := by
  rcases thetaSeq_pm K k with h | h <;> simp [h]

/-- The kneading determinant of an infinite letter sequence, `D_K(t) = ∑ θ_k t^k`. -/
noncomputable def DK (K : ℕ → USym) : ℂ → ℂ := powSum (fun k => (thetaSeq K k : ℂ))

/-- The polynomial `∑ c_k t^k` of a coefficient list `c` (the checker evaluates the same polynomial by Horner). -/
noncomputable def polyOf (c : List ℤ) (t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range c.length, ((c.getD k 0 : ℤ) : ℂ) * t ^ k

theorem theta_length (w : List USym) : (theta w).length = w.length + 1 := by
  simp [theta]

theorem theta_getElem? (w : List USym) (K : ℕ → USym) (hK : ∀ i (hi : i < w.length), K i = w[i]) :
    ∀ i, i ≤ w.length → (theta w)[i]? = some (thetaSeq K i) := by
  intro i
  induction i with
  | zero => intro _; simp [theta, thetaSeq]
  | succ i ih =>
    intro hi
    have hlt : i < w.length := by omega
    have h1 := ih (by omega)
    have hw : w[i]? = some (K i) := by rw [List.getElem?_eq_getElem hlt, hK i hlt]
    simp only [theta] at h1 ⊢
    rw [List.getElem?_succ_scanl, h1, hw]
    simp [thetaSeq]

theorem theta_getD (w : List USym) (K : ℕ → USym) (hK : ∀ i (hi : i < w.length), K i = w[i])
    (i : ℕ) (hi : i ≤ w.length) : (theta w).getD i 0 = thetaSeq K i := by
  rw [List.getD_eq_getElem?_getD, theta_getElem? w K hK i hi]
  rfl

/-- `Q_w` (the checker's polynomial with coefficient list `theta w`) is the truncation of `D_K` at degree `|w|`, for
every `K` that begins with `w`. -/
theorem polyOf_theta_eq_trunc (w : List USym) (K : ℕ → USym) (hK : ∀ i (hi : i < w.length), K i = w[i]) :
    polyOf (theta w) = trunc (fun k => (thetaSeq K k : ℂ)) w.length := by
  funext t
  unfold polyOf trunc
  rw [theta_length]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [theta_getD w K hK k (by simp at hk; omega)]

/-- **Cylinder bridge.** Let a certified record for the word `w` (`d = |w|`) give a radius `0 < ρ < 1` with
`ρ^(d+1)/(1-ρ) < |Q_w|` on `|t| = ρ` (the arc checks give `|Q_w| ≥ T + m`, `m > 0`), and let `Q_w` have zero count
one in `|t| < ρ` (what the winding test certifies). Then for every letter sequence `K` beginning with `w`, `D_K` has
exactly one zero in `|t| < ρ`, and it is simple. -/
theorem cylinder_bridge (w : List USym) (K : ℕ → USym) (hK : ∀ i (hi : i < w.length), K i = w[i])
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcirc : ∀ t ∈ sphere (0 : ℂ) ρ, ρ ^ (w.length + 1) / (1 - ρ) < ‖polyOf (theta w) t‖)
    (hcount : analyticDiskZeroCount (polyOf (theta w)) 0 ρ = 1) :
    AnalyticOnNhd ℂ (DK K) (closedBall 0 ρ) ∧
    (∃! z, z ∈ ball (0 : ℂ) ρ ∧ DK K z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, DK K z = 0 → analyticOrderAt (DK K) z = 1 := by
  rw [polyOf_theta_eq_trunc w K hK] at hcirc hcount
  exact ⟨analyticOnNhd_powSum_closedBall (norm_thetaSeq K) hρ1,
    (bridge_abstract (norm_thetaSeq K) hρ0 hρ1 hcirc hcount).2⟩

/-- The checker's tail constant `T = rp^(d+1)/(rq^d (rq - rp))` is `ρ^(d+1)/(1-ρ)` for `ρ = rp/rq`. -/
theorem tailConst_eq (rp rq d : ℕ) (h : rp < rq) :
    ((rp ^ (d + 1) : ℕ) : ℝ) / ((rq ^ d * (rq - rp) : ℕ) : ℝ) =
      ((rp : ℝ) / rq) ^ (d + 1) / (1 - (rp : ℝ) / rq) := by
  have hq : (0 : ℝ) < rq := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h)
  have hsub : (0 : ℝ) < (rq : ℝ) - rp := by
    have : (rp : ℝ) < rq := by exact_mod_cast h
    linarith
  have hq' : (rq : ℝ) ≠ 0 := hq.ne'
  have hsub' : (rq : ℝ) - rp ≠ 0 := hsub.ne'
  have h1 : (1 : ℝ) - (rp : ℝ) / rq = ((rq : ℝ) - rp) / rq := by field_simp
  push_cast [Nat.cast_sub h.le]
  rw [h1, div_pow, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hq') hsub') (mul_ne_zero (pow_ne_zero _ hq') hsub')]
  ring

/-! ## Periodic words -/

/-- For a periodic word `wC` of period `n = |w| + 1`, the paper's determinant `D_wC = P_wC/(1 - t^n)`, where `P_wC`
has the coefficient list `theta w` (`θ_0, ..., θ_(n-1)`). -/
noncomputable def DPer (w : List USym) (t : ℂ) : ℂ := polyOf (theta w) t / (1 - t ^ (w.length + 1))

/-- `∑ b_(k mod n) t^k = (∑_(k<n) b_k t^k)/(1 - t^n)` for `‖t‖ < 1`, `‖b‖ ≤ 1`, `n ≥ 1`. -/
theorem powSum_periodic {b : ℕ → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) {n : ℕ} (hn : 0 < n) {t : ℂ} (ht : ‖t‖ < 1) :
    powSum (fun k => b (k % n)) t = (∑ k ∈ Finset.range n, b k * t ^ k) / (1 - t ^ n) := by
  have hb' : ∀ k, ‖b (k % n)‖ ≤ 1 := fun k => hb _
  have hs := summable_powSum hb' ht
  have hsplit := hs.sum_add_tsum_nat_add n
  have htn : ‖t ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hn.ne'
  have hden : (1 : ℂ) - t ^ n ≠ 0 := by
    intro h
    have : t ^ n = 1 := by linear_combination -h
    rw [this, norm_one] at htn
    exact lt_irrefl _ htn
  have hfirst : ∑ k ∈ Finset.range n, b (k % n) * t ^ k = ∑ k ∈ Finset.range n, b k * t ^ k :=
    Finset.sum_congr rfl (fun k hk => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hk)])
  have htail : ∑' k, b ((k + n) % n) * t ^ (k + n) = t ^ n * powSum (fun k => b (k % n)) t := by
    rw [powSum, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    rw [Nat.add_mod_right, pow_add]
    ring
  rw [eq_div_iff hden]
  have key : powSum (fun k => b (k % n)) t =
      ∑ k ∈ Finset.range n, b k * t ^ k + t ^ n * powSum (fun k => b (k % n)) t := by
    conv_lhs => rw [powSum, ← hsplit]
    rw [hfirst, htail]
  linear_combination key

theorem norm_theta_getD (w : List USym) (k : ℕ) : ‖(((theta w).getD k 0 : ℤ) : ℂ)‖ ≤ 1 := by
  by_cases hk : k ≤ w.length
  · rw [theta_getD w (fun i => w.getD i USym.L) (fun i hi => by simp [List.getElem?_eq_getElem hi]) k hk]
    exact norm_thetaSeq _ _
  · rw [List.getD_eq_default _ _ (by rw [theta_length]; omega)]
    simp

/-- `D_wC` is the power series with the periodic coefficients `θ_(k mod n)` (all of absolute value one). -/
theorem DPer_eq_powSum (w : List USym) {t : ℂ} (ht : ‖t‖ < 1) :
    DPer w t = powSum (fun k => (((theta w).getD (k % (w.length + 1)) 0 : ℤ) : ℂ)) t := by
  rw [powSum_periodic (b := fun k => (((theta w).getD k 0 : ℤ) : ℂ)) (norm_theta_getD w)
    (Nat.succ_pos _) ht, DPer, polyOf, theta_length]

theorem DPer_eqOn (w : List USym) :
    EqOn (DPer w) (powSum (fun k => (((theta w).getD (k % (w.length + 1)) 0 : ℤ) : ℂ))) (ball 0 1) :=
  fun _t ht => DPer_eq_powSum w (by simpa using ht)

/-- **Periodic leaf bridge** (`T = 0`). If `P_wC` (coefficient list `theta w`) does not vanish on `|t| = ρ` and has
zero count one in `|t| < ρ`, then `D_wC = P_wC/(1-t^n)` has exactly one zero in `|t| < ρ`, and it is simple. -/
theorem leaf_bridge (w : List USym) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcirc : ∀ t ∈ sphere (0 : ℂ) ρ, 0 < ‖polyOf (theta w) t‖)
    (hcount : analyticDiskZeroCount (polyOf (theta w)) 0 ρ = 1) :
    AnalyticOnNhd ℂ (DPer w) (closedBall 0 ρ) ∧
    (∃! z, z ∈ ball (0 : ℂ) ρ ∧ DPer w z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, DPer w z = 0 → analyticOrderAt (DPer w) z = 1 := by
  set n := w.length + 1 with hn
  set P := polyOf (theta w) with hP
  have hPtr : P = trunc (fun k => (((theta w).getD k 0 : ℤ) : ℂ)) w.length := by
    funext t; simp only [hP, polyOf, trunc, theta_length]
  have hPan : AnalyticOnNhd ℂ P (closedBall 0 ρ) := by
    rw [hPtr]; exact fun z _ => analyticAt_trunc _ _ z
  have hb : ∀ z ∈ sphere (0 : ℂ) ρ, P z ≠ 0 := fun z hz => norm_pos_iff.mp (hcirc z hz)
  obtain ⟨⟨z0, hz0, huniq⟩, hord⟩ := unique_simple_zero_of_count_one hρ0 hPan hb hcount
  -- `u = (1 - t^n)⁻¹` is analytic and nonzero on the closed disc.
  have hden : ∀ z ∈ closedBall (0 : ℂ) ρ, (1 : ℂ) - z ^ n ≠ 0 := by
    intro z hz h
    have hz1 : ‖z‖ < 1 := lt_of_le_of_lt (by simpa using hz) hρ1
    have htn : ‖z ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz1 (by omega)
    have : z ^ n = 1 := by linear_combination -h
    rw [this, norm_one] at htn
    exact lt_irrefl _ htn
  let u : ℂ → ℂ := fun t => (1 - t ^ n)⁻¹
  have huan : AnalyticOnNhd ℂ u (closedBall 0 ρ) := fun z hz =>
    (analyticAt_const.sub (analyticAt_id.pow n)).inv (hden z hz)
  have hune : ∀ z ∈ closedBall (0 : ℂ) ρ, u z ≠ 0 := fun z hz => inv_ne_zero (hden z hz)
  have hDu : DPer w = P * u := by
    funext t; simp only [DPer, Pi.mul_apply, u, div_eq_mul_inv, hP, hn]
  have hDan : AnalyticOnNhd ℂ (DPer w) (closedBall 0 ρ) := by
    rw [hDu]; exact fun z hz => (hPan z hz).mul (huan z hz)
  have hzero : ∀ z ∈ closedBall (0 : ℂ) ρ, DPer w z = 0 ↔ P z = 0 := by
    intro z hz
    rw [hDu, Pi.mul_apply, mul_eq_zero]
    exact ⟨fun h => h.resolve_right (hune z hz), Or.inl⟩
  refine ⟨hDan, ⟨z0, ⟨hz0.1, (hzero z0 (ball_subset_closedBall hz0.1)).mpr hz0.2⟩, ?_⟩, ?_⟩
  · intro z hz
    exact huniq z ⟨hz.1, (hzero z (ball_subset_closedBall hz.1)).mp hz.2⟩
  · intro z hz hDz
    have hPz := (hzero z (ball_subset_closedBall hz)).mp hDz
    have hzc := ball_subset_closedBall hz
    rw [hDu, analyticOrderAt_mul (hPan z hzc) (huan z hzc), hord z hz hPz,
      (huan z hzc).analyticOrderAt_eq_zero.mpr (hune z hzc), add_zero]

/-- **Periodic word inside a cylinder.** A terminal record for `w` also covers the periodic words `w'C` with `w` a
prefix of `w'` (the paper's `(eq:tail)` applied to `D_{w'C}`). Under the cylinder hypotheses on `Q_w`, `D_{w'C}` has
exactly one zero in `|t| < ρ`, and it is simple. -/
theorem periodic_in_cylinder_bridge (w w' : List USym) (hpre : w <+: w')
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcirc : ∀ t ∈ sphere (0 : ℂ) ρ, ρ ^ (w.length + 1) / (1 - ρ) < ‖polyOf (theta w) t‖)
    (hcount : analyticDiskZeroCount (polyOf (theta w)) 0 ρ = 1) :
    AnalyticOnNhd ℂ (DPer w') (closedBall 0 ρ) ∧
    (∃! z, z ∈ ball (0 : ℂ) ρ ∧ DPer w' z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, DPer w' z = 0 → analyticOrderAt (DPer w') z = 1 := by
  set n := w'.length + 1 with hn
  set a : ℕ → ℂ := fun k => (((theta w').getD (k % n) 0 : ℤ) : ℂ) with ha_def
  have ha : ∀ k, ‖a k‖ ≤ 1 := fun k => norm_theta_getD w' _
  -- `K` = the letters of `w'` (then `L` forever); it begins with `w` and with `w'`.
  let K : ℕ → USym := fun i => w'.getD i USym.L
  have hK' : ∀ i (hi : i < w'.length), K i = w'[i] := fun i hi => by
    simp [K, List.getElem?_eq_getElem hi]
  have hK : ∀ i (hi : i < w.length), K i = w[i] := fun i hi => by
    rw [hK' i (Nat.lt_of_lt_of_le hi hpre.length_le), hpre.getElem hi]
  have hlen : w.length ≤ w'.length := hpre.length_le
  have htr : trunc a w.length = trunc (fun k => (thetaSeq K k : ℂ)) w.length := by
    funext t
    unfold trunc
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ w.length := by simp at hk; omega
    simp only [ha_def]
    rw [Nat.mod_eq_of_lt (by omega), theta_getD w' K hK' k (by omega)]
  have hQ : polyOf (theta w) = trunc a w.length := by
    rw [htr, polyOf_theta_eq_trunc w K hK]
  rw [hQ] at hcirc hcount
  obtain ⟨_, huniq, hord⟩ := bridge_abstract ha hρ0 hρ1 hcirc hcount
  have heq : EqOn (DPer w') (powSum a) (ball 0 1) := DPer_eqOn w'
  have hDan : AnalyticOnNhd ℂ (DPer w') (closedBall 0 ρ) := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hρ1 hz
    exact ((analyticOnNhd_powSum ha) z hz1).congr
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz1) (fun y hy => (heq hy).symm))
  have hbz : ∀ z ∈ ball (0 : ℂ) ρ, DPer w' z = powSum a z := fun z hz =>
    heq (ball_subset_ball hρ1.le hz)
  refine ⟨hDan, ?_, ?_⟩
  · obtain ⟨z0, hz0, hu⟩ := huniq
    refine ⟨z0, ⟨hz0.1, by rw [hbz z0 hz0.1]; exact hz0.2⟩, fun z hz => hu z ⟨hz.1, ?_⟩⟩
    rw [← hbz z hz.1]; exact hz.2
  · intro z hz hDz
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ1.le hz
    have hev : DPer w' =ᶠ[𝓝 z] powSum a :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz1) (fun y hy => heq hy)
    rw [analyticOrderAt_congr hev]
    exact hord z hz (by rw [← hbz z hz]; exact hDz)

end TeapotBridge

#print axioms TeapotBridge.analyticOnNhd_powSum_closedBall
#print axioms TeapotBridge.bridge_abstract
#print axioms TeapotBridge.cylinder_bridge
#print axioms TeapotBridge.leaf_bridge
#print axioms TeapotBridge.periodic_in_cylinder_bridge
#print axioms TeapotBridge.tailConst_eq
