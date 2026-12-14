/-
NOTICE: ported from github.com/alexodas/spectral_geometry, file SpectralGeometry/AnalyticRouche.lean,
commit 2efce4c76053051ce8f327038e7f5f22ee002eb7, licence Apache-2.0 (see LICENSE-spectral_geometry).
The upstream file carries no copyright header. Changes are listed in NOTICE.md at the repository root.
-/
module

public import RouchePort.AnalyticDiskZeroCount

public section

/-!
# Rouché's theorem and exact local zero multiplicities

A strict relative error on a circular boundary preserves the total
analytic zero order in the disk. Combined with local cofactor control,
this yields exactly `m` zeros, counted with multiplicity, and the existing
power bound for their locations. No simplicity is required.
-/

namespace SpectralGeometry

open Filter Metric Set
open scoped Topology

noncomputable section

theorem rouche_boundary_nonzero {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (herr : ∀ z ∈ sphere c R, ‖g z - f z‖ < ‖f z‖) :
    (∀ z ∈ sphere c R, f z ≠ 0) ∧ (∀ z ∈ sphere c R, g z ≠ 0) := by
  constructor
  · intro z hz
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (herr z hz))
  · intro z hz hgz
    have he := herr z hz
    simp [hgz] at he

/-- The boundary quotient lies in the disk of radius one about one. Its
principal logarithm is an explicit primitive of the difference of the
logarithmic derivatives along the circle. -/
theorem rouche_logDeriv_integral_eq {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (herr : ∀ z ∈ sphere c R, ‖g z - f z‖ < ‖f z‖) :
    (∮ z in C(c, R), logDeriv g z) = ∮ z in C(c, R), logDeriv f z := by
  obtain ⟨hfn, hgn⟩ := rouche_boundary_nonzero herr
  have hfi : CircleIntegrable (logDeriv f) c R :=
    ContinuousOn.circleIntegrable hR.le
      (analyticOnNhd_logDeriv (hf.mono sphere_subset_closedBall) hfn).continuousOn
  have hgi : CircleIntegrable (logDeriv g) c R :=
    ContinuousOn.circleIntegrable hR.le
      (analyticOnNhd_logDeriv (hg.mono sphere_subset_closedBall) hgn).continuousOn
  have hz : (∮ z in C(c, R), logDeriv g z - logDeriv f z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le
      (f := fun z => Complex.log (g z / f z))
    intro z hz
    have hratio : ‖g z / f z - 1‖ < 1 := by
      rw [div_sub_one (hfn z hz), norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (hfn z hz))).mpr (herr z hz)
    have hslit : g z / f z ∈ Complex.slitPlane :=
      Complex.ball_one_subset_slitPlane (mem_ball_iff_norm.mpr hratio)
    have hd := ((hg z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt.div
      (hf z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt (hfn z hz)).clog hslit
    have he : ((deriv g z * f z - g z * deriv f z) / f z ^ 2) / (g z / f z) =
        logDeriv g z - logDeriv f z := by
      simp only [logDeriv_apply]
      field_simp [hfn z hz, hgn z hz]
    simp only [Pi.div_apply] at hd
    rw [he] at hd
    exact hd.hasDerivWithinAt
  rw [circleIntegral.integral_sub hgi hfi] at hz
  exact sub_eq_zero.mp hz

/-- Rouché's theorem for a positive-radius disk. Analyticity is required
on a neighborhood of the closed disk. The strict boundary inequality
also proves both boundary zero exclusions. -/
theorem analytic_disk_rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (herr : ∀ z ∈ sphere c R, ‖g z - f z‖ < ‖f z‖) :
    analyticDiskZeroCount g c R = analyticDiskZeroCount f c R := by
  obtain ⟨hfn, hgn⟩ := rouche_boundary_nonzero herr
  have he := rouche_logDeriv_integral_eq hR hf hg herr
  rw [analytic_disk_argument_principle hR hg hgn,
    analytic_disk_argument_principle hR hf hfn] at he
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact_mod_cast mul_right_cancel₀ hc he

end
end SpectralGeometry
