import TeapotBridge.Count

/-!
# The composed bridge: a passing record gives exactly one simple zero of `D_K`

`checkRec_cylinder`: if the checker accepts a certified record for the word `w`, then with `ρ = rp/rq`,
`0 < ρ < 1` and for every letter sequence `K` in the cylinder `[w]`, `D_K` is analytic on a neighbourhood of
`|t| ≤ ρ`, has zero count one in `|t| < ρ`, exactly one zero there, and that zero is simple.
`checkRec_leaf` and `checkRec_periodic` are the same for the periodic leaf `wC` and for the periodic words `w'C`
with `w` a prefix of `w'`. No hypothesis is left: parts (a) and (b) are `checkRec_cert_circle` and `circleOk_count`.

`sanity_leaf_RLC` runs the whole chain on one concrete record (leaf `RLC`, `P = 1 - t - t²`, `ρ = 4/5`), with the
checker evaluated by the kernel (`decide +kernel`).
-/

open Metric Set Filter Complex
open scoped ComplexConjugate

namespace TeapotBridge
open TeapotUpper SpectralGeometry

/-- The checker's degree `d = |c| - 1` is `|w|`, so the checker's `T` is `tailConst_eq` at `d = |w|`. -/
theorem checker_T_eq (w : List USym) (rp rq : ℕ) (h : rp < rq) :
    ((rp ^ ((theta w).length - 1 + 1) : ℕ) : ℝ) / ((rq ^ ((theta w).length - 1) * (rq - rp) : ℕ) : ℝ) =
      ((rp : ℝ) / rq) ^ (w.length + 1) / (1 - (rp : ℝ) / rq) := by
  have : (theta w).length - 1 = w.length := by simp [theta_length]
  rw [this]; exact tailConst_eq rp rq w.length h

theorem checkRec_cert_facts {w : List USym} {leaf : Bool} {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w leaf (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < rp ∧ rp < rq ∧ 0 < mp ∧ 0 < mq ∧ circleOk (theta w) leaf rp rq mp mq t0 l0 t1 l1 = true := by
  simp only [checkRec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hrp⟩, hrq⟩, -⟩, hmp⟩, hmq⟩, hc⟩ := h
  exact ⟨hrp, hrq, hmp, hmq, hc⟩

/-- **Part (b) for a record.** A passing certified record gives zero count one for `Q_w` in `|t| < rp/rq`. -/
theorem checkRec_count {w : List USym} {leaf : Bool} {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w leaf (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    analyticDiskZeroCount (polyOf (theta w)) 0 ((rp : ℝ) / rq) = 1 := by
  obtain ⟨hrp, hrq, hmp, hmq, hc⟩ := checkRec_cert_facts h
  exact circleOk_count hrp hrq hmp hmq hc

/-- **Composed theorem, cylinder.** A certified record for `w` accepted by `checkRec` gives, for every `K` in the
cylinder `[w]`: `D_K` analytic near `|t| ≤ ρ`, zero count one in `|t| < ρ`, exactly one zero there, and it is
simple (`ρ = rp/rq`, `0 < ρ < 1`). -/
theorem checkRec_cylinder (w : List USym) (K : ℕ → USym) (hK : ∀ i (hi : i < w.length), K i = w[i])
    {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w false (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (rp : ℝ) / rq ∧ (rp : ℝ) / rq < 1 ∧
    AnalyticOnNhd ℂ (DK K) (closedBall 0 ((rp : ℝ) / rq)) ∧
    analyticDiskZeroCount (DK K) 0 ((rp : ℝ) / rq) = 1 ∧
    (∃! z, z ∈ ball (0 : ℂ) ((rp : ℝ) / rq) ∧ DK K z = 0) ∧
    ∀ z ∈ ball (0 : ℂ) ((rp : ℝ) / rq), DK K z = 0 → analyticOrderAt (DK K) z = 1 := by
  obtain ⟨hρ0, hρ1, hcirc⟩ := checkRec_cert_circle w h
  have hcount := checkRec_count h
  obtain ⟨han, hu, ho⟩ := cylinder_bridge w K hK hρ0 hρ1 hcirc hcount
  have hcirc' := hcirc
  have hcount' := hcount
  rw [polyOf_theta_eq_trunc w K hK] at hcirc' hcount'
  exact ⟨hρ0, hρ1, han, (bridge_abstract (norm_thetaSeq K) hρ0 hρ1 hcirc' hcount').1, hu, ho⟩

/-- **Composed theorem, periodic leaf.** A certified leaf record for `wC` accepted by `checkRec` gives: `D_wC`
analytic near `|t| ≤ ρ` with exactly one zero in `|t| < ρ`, and it is simple. -/
theorem checkRec_leaf (w : List USym) {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w true (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (rp : ℝ) / rq ∧ (rp : ℝ) / rq < 1 ∧
    AnalyticOnNhd ℂ (DPer w) (closedBall 0 ((rp : ℝ) / rq)) ∧
    (∃! z, z ∈ ball (0 : ℂ) ((rp : ℝ) / rq) ∧ DPer w z = 0) ∧
    ∀ z ∈ ball (0 : ℂ) ((rp : ℝ) / rq), DPer w z = 0 → analyticOrderAt (DPer w) z = 1 := by
  obtain ⟨hρ0, hρ1, hcirc⟩ := checkRec_leaf_circle w h
  exact ⟨hρ0, hρ1, leaf_bridge w hρ0 hρ1 hcirc (checkRec_count h)⟩

/-- **Composed theorem, periodic words in a cylinder.** A certified record for `w` accepted by `checkRec` also
gives, for every periodic word `w'C` with `w` a prefix of `w'`: `D_{w'C}` has exactly one zero in `|t| < ρ`, and it
is simple. -/
theorem checkRec_periodic (w w' : List USym) (hpre : w <+: w') {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w false (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (rp : ℝ) / rq ∧ (rp : ℝ) / rq < 1 ∧
    AnalyticOnNhd ℂ (DPer w') (closedBall 0 ((rp : ℝ) / rq)) ∧
    (∃! z, z ∈ ball (0 : ℂ) ((rp : ℝ) / rq) ∧ DPer w' z = 0) ∧
    ∀ z ∈ ball (0 : ℂ) ((rp : ℝ) / rq), DPer w' z = 0 → analyticOrderAt (DPer w') z = 1 := by
  obtain ⟨hρ0, hρ1, hcirc⟩ := checkRec_cert_circle w h
  exact ⟨hρ0, hρ1, periodic_in_cylinder_bridge w w' hpre hρ0 hρ1 hcirc (checkRec_count h)⟩

/-! ## Sanity instance: the leaf `RLC` -/

/-- The record: `τ_a = 63/100`, `ρ = 4/5`, `m = 1/100`, both quarter trees the complete dyadic tree of depth 3
(bits `29284`, length `15`). Found and replayed with the exact Python replica `sanity_record.py`. -/
theorem sanity_record_passes :
    checkRec [USym.R, USym.L] true (.cert 63 100 4 5 1 100 29284 15 29284 15) = true := by
  decide +kernel

/-- `P_RLC = 1 - t - t²`. -/
theorem polyOf_RL (t : ℂ) : polyOf (theta [USym.R, USym.L]) t = 1 - t - t ^ 2 := by
  simp [polyOf, theta, Finset.sum_range_succ]; ring

/-- The whole chain on one record: `D_RLC = (1 - t - t²)/(1 - t³)` has exactly one zero in `|t| < 4/5`, and it is
simple. (It is `(√5 - 1)/2 ≈ 0.618`.) -/
theorem sanity_leaf_RLC :
    (∃! z, z ∈ ball (0 : ℂ) ((4 : ℕ) / (5 : ℕ) : ℝ) ∧ DPer [USym.R, USym.L] z = 0) ∧
    ∀ z ∈ ball (0 : ℂ) ((4 : ℕ) / (5 : ℕ) : ℝ), DPer [USym.R, USym.L] z = 0 →
      analyticOrderAt (DPer [USym.R, USym.L]) z = 1 :=
  (checkRec_leaf [USym.R, USym.L] sanity_record_passes).2.2.2

/-- The count of `P_RLC` itself, from the checker. -/
theorem sanity_count_RL :
    analyticDiskZeroCount (fun t : ℂ => 1 - t - t ^ 2) 0 ((4 : ℕ) / (5 : ℕ) : ℝ) = 1 := by
  have h := checkRec_count sanity_record_passes
  have e : polyOf (theta [USym.R, USym.L]) = fun t : ℂ => 1 - t - t ^ 2 := funext polyOf_RL
  rwa [e] at h

end TeapotBridge

#print axioms TeapotBridge.checkRec_cert_circle
#print axioms TeapotBridge.checkRec_leaf_circle
#print axioms TeapotBridge.circleOk_circle
#print axioms TeapotBridge.circleOk_count
#print axioms TeapotBridge.checkRec_count
#print axioms TeapotBridge.checkRec_cylinder
#print axioms TeapotBridge.checkRec_leaf
#print axioms TeapotBridge.checkRec_periodic
#print axioms TeapotBridge.checker_T_eq
#print axioms TeapotBridge.sanity_record_passes
#print axioms TeapotBridge.sanity_leaf_RLC
#print axioms TeapotBridge.sanity_count_RL
