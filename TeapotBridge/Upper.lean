import TeapotBridge.Composed
import TeapotBridge.Walk
import TeapotBridge.Segment

/-!
# Lemma cyl, the cover, and Theorem 1 (upper part) from `checkCert T = true`

Goals (2)-(4) of lean-bridge3.

* `LeastZero D t₀`, `tZero`, `sOf`: the least zero `t₀` of `D` in `(0, 1)` and `s = 1/t₀` (paper, Section 2);
  `leastZero_tZero` (the infimum of the zero set is attained when a zero exists, for `D_K` and `D_wC`) and
  `tZero_eq` (any least zero is `tZero`).
* Real-axis facts: `D_K` and `D_wC` are real, continuous on `[0, τ]` for `τ < 1`, equal to `1` at `0`, and obey the
  tail bound `(eq:tail)` against `Q_v` for every prefix `v` (`DK_tail`, `DPer_tail`).
* Entropy brackets: `bracket_zero` (upper bracket `D^hi_v(τ_a) < 0` gives a zero in `(0, τ_a)`), `skip_ne_zero`
  (lower bracket `g_v > 0` on `[0, τ_b]` gives no zero there).
* Skip records (goal 2): `skip_record_inf`, `skip_record_per`, `skip_record_leaf`: a passing skip record gives no zero
  of `D` in `(0, τ_b]` with `τ_b ≥ 1/q₀`, so `s(K) < q₀` or `s(K)` is undefined.
* Lemma cyl (goal 3): `record_inf`, `record_per`, `record_leaf`: a passing record at a prefix proves the conclusion of
  Theorem 1 for every `K` of its cylinder with `s(K) ≥ q₀`.
* The cover (goal 3): `teapot_upper_inf`, `teapot_upper_per` combine `Walk.walk_cover_*` with these.
* Final shape (goal 4): `teapot_theorem1_inf`, `teapot_theorem1_per`: for any tree `T` with `checkCert T = true`,
  every admissible `K` (infinite over `{L, R}`, or periodic `wC`) whose `D_K` has a zero in `(0, 1)` and with
  `s(K) ≥ q₀` has `1/s(K)` as the only zero of `D_K` in `|t| ≤ s(K)^(-1/2)`, and it is simple.
-/

namespace TeapotBridge
open TeapotUpper USym Metric Set

/-! ## The threshold, the least zero, `s` -/

/-- `q₀ = 3062231401312029/2000000000000000`. -/
noncomputable def q0 : ℝ := (qn : ℝ) / qd

theorem q0_pos : 0 < q0 := by unfold q0; norm_num [qn, qd]

theorem one_div_q0 : 1 / q0 = (qd : ℝ) / qn := by unfold q0; rw [one_div_div]

/-- `t₀` is the least zero of `D` in `(0, 1)`. -/
def LeastZero (D : ℂ → ℂ) (t0 : ℝ) : Prop :=
  0 < t0 ∧ t0 < 1 ∧ D t0 = 0 ∧ ∀ x : ℝ, 0 < x → x < t0 → D x ≠ 0

/-- The least zero of `D` in `(0, 1)`, as the infimum of the zero set. -/
noncomputable def tZero (D : ℂ → ℂ) : ℝ := sInf {x : ℝ | 0 < x ∧ x < 1 ∧ D x = 0}

/-- The growth rate `s = 1/t₀` (paper, Section 2). -/
noncomputable def sOf (D : ℂ → ℂ) : ℝ := 1 / tZero D

theorem tZero_eq {D : ℂ → ℂ} {t0 : ℝ} (h : LeastZero D t0) : tZero D = t0 := by
  obtain ⟨h0, h1, hD, hl⟩ := h
  refine IsLeast.csInf_eq ⟨⟨h0, h1, hD⟩, fun x hx => ?_⟩
  by_contra hlt
  exact hl x hx.1 (lt_of_not_ge hlt) hx.2.2

theorem leastZero_tZero {D : ℂ → ℂ} (hcont : ∀ τ < 1, ContinuousOn (fun x : ℝ => D x) (Icc 0 τ))
    (h0 : D 0 ≠ 0) (hex : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ D x = 0) : LeastZero D (tZero D) := by
  obtain ⟨x1, hx10, hx11, hx1⟩ := hex
  set Z := Icc (0 : ℝ) x1 ∩ (fun x : ℝ => D x) ⁻¹' {0} with hZ
  have hZc : IsClosed Z := (hcont x1 hx11).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZne : Z.Nonempty := ⟨x1, ⟨hx10.le, le_refl _⟩, hx1⟩
  have hZb : BddBelow Z := ⟨0, fun x hx => hx.1.1⟩
  have hm := hZc.csInf_mem hZne hZb
  set m := sInf Z
  have hDm : D m = 0 := hm.2
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le hm.1.1 with h | h
    · exfalso; rw [← h] at hDm; exact h0 (by simpa using hDm)
    · exact h
  have hmx1 : m ≤ x1 := csInf_le hZb ⟨⟨hx10.le, le_refl _⟩, hx1⟩
  have hleast : IsLeast {x : ℝ | 0 < x ∧ x < 1 ∧ D x = 0} m := by
    refine ⟨⟨hm0, lt_of_le_of_lt hmx1 hx11, hDm⟩, fun x hx => ?_⟩
    by_cases hxx : x ≤ x1
    · exact csInf_le hZb ⟨⟨hx.1.le, hxx⟩, hx.2.2⟩
    · linarith
  have hT : tZero D = m := hleast.csInf_eq
  rw [hT]
  refine ⟨hm0, lt_of_le_of_lt hmx1 hx11, hDm, fun x hx0 hxm hDx => ?_⟩
  have := hleast.2 ⟨hx0, by linarith, hDx⟩
  linarith

/-! ## `D_K` and `D_wC` on the real axis -/

theorem DK_ofReal (K : ℕ → USym) (x : ℝ) : DK K x = ((∑' k, (thetaSeq K k : ℝ) * x ^ k : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]; simp [DK, powSum]

theorem DK_im (K : ℕ → USym) (x : ℝ) : (DK K x).im = 0 := by rw [DK_ofReal]; exact Complex.ofReal_im _

theorem DK_zero (K : ℕ → USym) : DK K 0 = 1 := by
  simp only [DK, powSum]
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp [thetaSeq]

theorem DK_continuousOn (K : ℕ → USym) {τ : ℝ} (hτ : τ < 1) :
    ContinuousOn (fun x : ℝ => DK K x) (Icc 0 τ) := by
  have h := (analyticOnNhd_powSum (norm_thetaSeq K)).continuousOn
  refine h.comp Complex.continuous_ofReal.continuousOn (fun x hx => ?_)
  simp only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  linarith [hx.2]

theorem norm_ofReal_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : ‖(x : ℂ)‖ < 1 := by
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]

/-- `(eq:tail)` on the real axis for `K` in the cylinder `[v]`. -/
theorem DK_tail (K : ℕ → USym) (v : List USym) (hK : ∀ i (hi : i < v.length), K i = v[i]) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) : ‖DK K x - polyOf (theta v) x‖ ≤ x ^ (v.length + 1) / (1 - x) := by
  rw [polyOf_theta_eq_trunc v K hK]
  have h := norm_powSum_sub_trunc_le (norm_thetaSeq K) (norm_ofReal_lt_one hx0 hx1) v.length
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h
  exact h

theorem DPer_ofReal (w : List USym) (x : ℝ) :
    DPer w x = ((polyR (theta w) x / (1 - x ^ (w.length + 1)) : ℝ) : ℂ) := by
  rw [DPer, polyOf_ofReal]; push_cast; rfl

theorem DPer_im (w : List USym) (x : ℝ) : (DPer w x).im = 0 := by rw [DPer_ofReal]; exact Complex.ofReal_im _

theorem theta_eq_cons (w : List USym) : ∃ l, theta w = 1 :: l := by
  cases w <;> simp [theta]

theorem polyR_theta_zero (w : List USym) : polyR (theta w) 0 = 1 := by
  obtain ⟨l, hl⟩ := theta_eq_cons w
  rw [hl, polyR_cons]; simp

theorem DPer_zero (w : List USym) : DPer w 0 = 1 := by
  have h := DPer_ofReal w 0
  rw [Complex.ofReal_zero] at h
  rw [h, polyR_theta_zero]; simp

theorem one_sub_pow_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) : 0 < 1 - x ^ (n + 1) := by
  have : x ^ (n + 1) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  linarith

theorem DPer_continuousOn (w : List USym) {τ : ℝ} (hτ : τ < 1) :
    ContinuousOn (fun x : ℝ => DPer w x) (Icc 0 τ) := by
  have e : (fun x : ℝ => DPer w x) =
      fun x : ℝ => ((polyR (theta w) x / (1 - x ^ (w.length + 1)) : ℝ) : ℂ) := funext (DPer_ofReal w)
  rw [e]
  refine Complex.continuous_ofReal.comp_continuousOn
    ((continuous_polyR _).continuousOn.div (by fun_prop) (fun x hx => ?_))
  exact (one_sub_pow_pos hx.1 (lt_of_le_of_lt hx.2 hτ) _).ne'

/-- `(eq:tail)` on the real axis for a periodic word `w'C` in the cylinder `[v]`. -/
theorem DPer_tail (w' v : List USym) (hpre : v <+: w') {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ‖DPer w' x - polyOf (theta v) x‖ ≤ x ^ (v.length + 1) / (1 - x) := by
  set n := w'.length + 1 with hn
  set a : ℕ → ℂ := fun k => (((theta w').getD (k % n) 0 : ℤ) : ℂ) with ha_def
  have ha : ∀ k, ‖a k‖ ≤ 1 := fun k => norm_theta_getD w' _
  let K : ℕ → USym := fun i => w'.getD i USym.L
  have hK' : ∀ i (hi : i < w'.length), K i = w'[i] := fun i hi => by
    simp [K, List.getElem?_eq_getElem hi]
  have hK : ∀ i (hi : i < v.length), K i = v[i] := fun i hi => by
    rw [hK' i (Nat.lt_of_lt_of_le hi hpre.length_le), hpre.getElem hi]
  have hlen : v.length ≤ w'.length := hpre.length_le
  have hQ : polyOf (theta v) = trunc a v.length := by
    rw [polyOf_theta_eq_trunc v K hK]
    funext t
    unfold trunc
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ v.length := by simp at hk; omega
    simp only [ha_def]
    rw [Nat.mod_eq_of_lt (by omega), theta_getD w' K hK' k (by omega)]
  have hxn := norm_ofReal_lt_one hx0 hx1
  rw [DPer_eq_powSum w' hxn, hQ]
  have h := norm_powSum_sub_trunc_le ha hxn v.length
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h
  exact h

/-! ## Entropy brackets -/

theorem ivt_zero {D : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hcont : ContinuousOn (fun x : ℝ => D x) (Icc 0 τ))
    (hreal : ∀ x : ℝ, (D x).im = 0) (h0 : D 0 = 1) (hneg : (D τ).re < 0) :
    ∃ x ∈ Ioo (0 : ℝ) τ, D x = 0 := by
  have hc : ContinuousOn (fun x : ℝ => (D x).re) (Icc 0 τ) := Complex.continuous_re.comp_continuousOn hcont
  have h0' : (D ((0 : ℝ) : ℂ)).re = 1 := by rw [Complex.ofReal_zero, h0, Complex.one_re]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hτ.le hc ⟨hneg, by rw [h0']; exact one_pos⟩
  exact ⟨x, hx, Complex.ext (by simpa using hx0) (by simpa using hreal x)⟩

theorem re_le_of_tail {D : ℂ → ℂ} {c : List ℤ} {x T : ℝ} (h : ‖D x - polyOf c x‖ ≤ T) :
    (D x).re ≤ polyR c x + T := by
  have h1 := Complex.re_le_norm (D x - polyOf c x)
  rw [Complex.sub_re, polyOf_ofReal, Complex.ofReal_re] at h1
  rw [polyOf_ofReal] at h
  linarith

/-- Upper bracket: `D^hi(τ) = Q(τ) + T < 0` gives a zero of `D` in `(0, τ)`. -/
theorem bracket_zero {D : ℂ → ℂ} {c : List ℤ} {τ T : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (fun x : ℝ => D x) (Icc 0 τ)) (hreal : ∀ x : ℝ, (D x).im = 0) (h0 : D 0 = 1)
    (htail : ‖D τ - polyOf c τ‖ ≤ T) (hneg : polyR c τ + T < 0) : ∃ x ∈ Ioo (0 : ℝ) τ, D x = 0 :=
  ivt_zero hτ hcont hreal h0 (by linarith [re_le_of_tail htail])

theorem ne_zero_of_tail {D : ℂ → ℂ} {c : List ℤ} {x T : ℝ} (htail : ‖D x - polyOf c x‖ ≤ T)
    (hpos : T < polyR c x) : D x ≠ 0 := by
  intro hD
  rw [hD, zero_sub, norm_neg, polyOf_ofReal, Complex.norm_real, Real.norm_eq_abs] at htail
  have := le_abs_self (polyR c x)
  linarith

/-- Lower bracket: `g_v(x) > 0` and the tail bound give `D(x) ≠ 0`. -/
theorem skip_ne_zero {D : ℂ → ℂ} {v : List USym} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (htail : ‖D x - polyOf (theta v) x‖ ≤ x ^ (v.length + 1) / (1 - x))
    (hg : 0 < polyR (gcoef (theta v)) x) : D x ≠ 0 := by
  have hth : theta v ≠ [] := by obtain ⟨l, hl⟩ := theta_eq_cons v; rw [hl]; simp
  rw [polyR_gcoef _ hth, theta_length] at hg
  refine ne_zero_of_tail htail ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-! ## What a certified record states on the real axis -/

theorem safe_real {rp rq qd' qn' ap aq : ℕ} (hrq : 0 < rq) (hqn : 0 < qn') (haq : 0 < aq)
    (h : rq * rq * qd' < rp * rp * qn' ∨ ap * rq * rq ≤ rp * rp * aq) :
    (qd' : ℝ) / qn' < ((rp : ℝ) / rq) ^ 2 ∨ (ap : ℝ) / aq ≤ ((rp : ℝ) / rq) ^ 2 := by
  have hrqR : (0 : ℝ) < rq := by exact_mod_cast hrq
  have hqnR : (0 : ℝ) < qn' := by exact_mod_cast hqn
  have haqR : (0 : ℝ) < aq := by exact_mod_cast haq
  rw [div_pow]
  rcases h with h | h
  · left
    have h' : ((rq * rq * qd' : ℕ) : ℝ) < ((rp * rp * qn' : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [div_lt_div_iff₀ hqnR (by positivity)]
    nlinarith [h']
  · right
    have h' : ((ap * rq * rq : ℕ) : ℝ) ≤ ((rp * rp * aq : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [div_le_div_iff₀ haqR (by positivity)]
    nlinarith [h']

/-- A certified cylinder record: `0 < τ_a < 1`, `D^hi_w(τ_a) = Q_w(τ_a) + τ_a^(d+1)/(1-τ_a) < 0`, and the safe
radius `ρ² q₀ > 1` or `ρ² ≥ τ_a`. -/
theorem checkRec_cert_bracket {w : List USym} {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w false (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (ap : ℝ) / aq ∧ (ap : ℝ) / aq < 1 ∧
    polyR (theta w) ((ap : ℝ) / aq) + ((ap : ℝ) / aq) ^ (w.length + 1) / (1 - (ap : ℝ) / aq) < 0 ∧
    ((qd : ℝ) / qn < ((rp : ℝ) / rq) ^ 2 ∨ (ap : ℝ) / aq ≤ ((rp : ℝ) / rq) ^ 2) := by
  simp only [checkRec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hap, haq⟩, hbr⟩, hrp⟩, hrq⟩, hsafe⟩, -⟩, -⟩, -⟩ := h
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsafe
  have haq0 : 0 < aq := by omega
  have haqR : (0 : ℝ) < aq := by exact_mod_cast haq0
  have hapR : (0 : ℝ) < ap := by exact_mod_cast hap
  have hlt : (ap : ℝ) < aq := by exact_mod_cast haq
  have hτ1 : (ap : ℝ) / aq < 1 := (div_lt_one haqR).mpr hlt
  have hH := hom_eq' (theta w) (ap : ℤ) aq haq0 (n := w.length) (by rw [theta_length])
  refine ⟨by positivity, hτ1, ?_, safe_real (by omega) (by norm_num [qn]) haq0 hsafe⟩
  have hbrR : (hom (theta w) (ap : ℤ) aq : ℝ) * ((aq : ℝ) - ap) + (ap : ℝ) ^ (w.length + 1) < 0 := by
    have := (Int.cast_lt (R := ℝ)).mpr hbr
    push_cast [Nat.cast_sub haq.le] at this
    exact this
  rw [hH] at hbrR
  push_cast at hbrR
  set Q := polyR (theta w) ((ap : ℝ) / aq)
  have hden : (0 : ℝ) < 1 - (ap : ℝ) / aq := by linarith
  have key : (aq : ℝ) ^ w.length * Q * ((aq : ℝ) - ap) + (ap : ℝ) ^ (w.length + 1) =
      (aq : ℝ) ^ (w.length + 1) * (1 - (ap : ℝ) / aq) *
        (Q + ((ap : ℝ) / aq) ^ (w.length + 1) / (1 - (ap : ℝ) / aq)) := by
    rw [div_pow]
    field_simp
    ring
  rw [key] at hbrR
  by_contra hc
  rw [not_lt] at hc
  have : 0 ≤ (aq : ℝ) ^ (w.length + 1) * (1 - (ap : ℝ) / aq) *
      (Q + ((ap : ℝ) / aq) ^ (w.length + 1) / (1 - (ap : ℝ) / aq)) :=
    mul_nonneg (mul_nonneg (by positivity) hden.le) hc
  linarith

/-- A certified leaf record: `0 < τ_a < 1`, `P_wC(τ_a) < 0`, and the safe radius. -/
theorem checkRec_leaf_bracket {w : List USym} {ap aq rp rq mp mq t0 l0 t1 l1 : ℕ}
    (h : checkRec w true (.cert ap aq rp rq mp mq t0 l0 t1 l1) = true) :
    0 < (ap : ℝ) / aq ∧ (ap : ℝ) / aq < 1 ∧ polyR (theta w) ((ap : ℝ) / aq) < 0 ∧
    ((qd : ℝ) / qn < ((rp : ℝ) / rq) ^ 2 ∨ (ap : ℝ) / aq ≤ ((rp : ℝ) / rq) ^ 2) := by
  simp only [checkRec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hap, haq⟩, hbr⟩, hrp⟩, hrq⟩, hsafe⟩, -⟩, -⟩, -⟩ := h
  simp only [↓reduceIte, decide_eq_true_eq] at hbr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsafe
  have haq0 : 0 < aq := by omega
  have haqR : (0 : ℝ) < aq := by exact_mod_cast haq0
  have hapR : (0 : ℝ) < ap := by exact_mod_cast hap
  have hlt : (ap : ℝ) < aq := by exact_mod_cast haq
  have hτ1 : (ap : ℝ) / aq < 1 := (div_lt_one haqR).mpr hlt
  have hH := hom_eq' (theta w) (ap : ℤ) aq haq0 (n := w.length) (by rw [theta_length])
  refine ⟨by positivity, hτ1, ?_, safe_real (by omega) (by norm_num [qn]) haq0 hsafe⟩
  have hbrR : (hom (theta w) (ap : ℤ) aq : ℝ) < 0 := by exact_mod_cast hbr
  rw [hH] at hbrR
  push_cast at hbrR
  by_contra hc
  rw [not_lt] at hc
  have : 0 ≤ (aq : ℝ) ^ w.length * polyR (theta w) ((ap : ℝ) / aq) := mul_nonneg (by positivity) hc
  linarith

/-! ## Lemma cyl -/

/-- The last step of Lemma cyl: exactly one zero in `|t| < ρ`, simple, and `t₀ < ρ²` give that `t₀` is the only
zero in `|t| ≤ √t₀ = s^(-1/2)`, and it is simple. -/
theorem cyl_conclusion {D : ℂ → ℂ} {ρ t0 : ℝ} (hρ0 : 0 < ρ)
    (huniq : ∃! z, z ∈ ball (0 : ℂ) ρ ∧ D z = 0)
    (hord : ∀ z ∈ ball (0 : ℂ) ρ, D z = 0 → analyticOrderAt D z = 1)
    (ht0 : LeastZero D t0) (hρt : t0 < ρ ^ 2) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt t0), D z = 0 → z = t0) ∧ analyticOrderAt D t0 = 1 := by
  obtain ⟨h0, h1, hD, -⟩ := ht0
  have hs : Real.sqrt t0 < ρ := by
    rw [show ρ = Real.sqrt (ρ ^ 2) from (Real.sqrt_sq hρ0.le).symm]
    exact Real.sqrt_lt_sqrt h0.le hρt
  have ht0s : t0 ≤ Real.sqrt t0 := by
    have hs1 : Real.sqrt t0 ≤ 1 := Real.sqrt_le_one.mpr h1.le
    have hss : Real.sqrt t0 * Real.sqrt t0 = t0 := Real.mul_self_sqrt h0.le
    nlinarith [Real.sqrt_nonneg t0]
  have htb : (t0 : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; linarith
  obtain ⟨z0, -, hu⟩ := huniq
  refine ⟨fun z hz hDz => ?_, hord _ htb hD⟩
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hs
  rw [hu z ⟨hzb, hDz⟩, hu _ ⟨htb, hD⟩]

/-- From the safe radius to `t₀ < ρ²`: either `ρ² > 1/q₀ ≥ t₀`, or `ρ² ≥ τ_a` and `D` has a zero in `(0, τ_a)`. -/
theorem safe_t0 {D : ℂ → ℂ} {ρ τa t0 : ℝ} (ht0 : LeastZero D t0) (hq : q0 ≤ 1 / t0)
    (hsafe : (qd : ℝ) / qn < ρ ^ 2 ∨ τa ≤ ρ ^ 2) (hzero : τa ≤ ρ ^ 2 → ∃ x ∈ Ioo (0 : ℝ) τa, D x = 0) :
    t0 < ρ ^ 2 := by
  obtain ⟨h0, -, -, hl⟩ := ht0
  rcases hsafe with h | h
  · have : t0 ≤ 1 / q0 := by
      rw [le_div_iff₀ q0_pos]; rw [le_div_iff₀ h0] at hq; linarith
    rw [one_div_q0] at this
    linarith
  · obtain ⟨x, hx, hDx⟩ := hzero h
    have : t0 ≤ x := by
      by_contra hc; exact hl x hx.1 (lt_of_not_ge hc) hDx
    linarith [hx.2]

theorem t0_le_tau {t0 bp bq : ℝ} (h0 : 0 < t0) (hq : q0 ≤ 1 / t0) (hb : qd / qn ≤ bp / bq) :
    t0 ≤ bp / bq := by
  have : t0 ≤ 1 / q0 := by rw [le_div_iff₀ q0_pos]; rw [le_div_iff₀ h0] at hq; linarith
  rw [one_div_q0] at this
  linarith

/-! ### Skip records (goal 2) -/

/-- **Skip, cylinder.** A passing skip record for `v` gives `τ_b ≥ 1/q₀` and no zero of `D_K` in `[0, τ_b]` for every
`K` in `[v]`: so `s(K) < q₀`, or `D_K` has no zero in `(0, 1)`. -/
theorem skip_record_inf (K : ℕ → USym) {v : List USym} (hK : ∀ i (hi : i < v.length), K i = v[i])
    {bp bq seg segLen : ℕ} (h : checkRec v false (.skip bp bq seg segLen) = true) :
    (qd : ℝ) / qn ≤ (bp : ℝ) / bq ∧ ∀ x ∈ Icc (0 : ℝ) ((bp : ℝ) / bq), DK K x ≠ 0 := by
  obtain ⟨-, hbq, hq, hpos⟩ := checkRec_skip h
  have hbqR : (0 : ℝ) < bq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hbq
  have hτ1 : (bp : ℝ) / bq < 1 := (div_lt_one hbqR).mpr (by exact_mod_cast hbq)
  refine ⟨hq, fun x hx => ?_⟩
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 hτ1
  exact skip_ne_zero hx.1 hx1 (DK_tail K v hK hx.1 hx1) (by simpa using hpos x hx)

/-- **Skip, periodic word in a cylinder.** -/
theorem skip_record_per (w' : List USym) {v : List USym} (hpre : v <+: w')
    {bp bq seg segLen : ℕ} (h : checkRec v false (.skip bp bq seg segLen) = true) :
    (qd : ℝ) / qn ≤ (bp : ℝ) / bq ∧ ∀ x ∈ Icc (0 : ℝ) ((bp : ℝ) / bq), DPer w' x ≠ 0 := by
  obtain ⟨-, hbq, hq, hpos⟩ := checkRec_skip h
  have hbqR : (0 : ℝ) < bq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hbq
  have hτ1 : (bp : ℝ) / bq < 1 := (div_lt_one hbqR).mpr (by exact_mod_cast hbq)
  refine ⟨hq, fun x hx => ?_⟩
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 hτ1
  exact skip_ne_zero hx.1 hx1 (DPer_tail w' v hpre hx.1 hx1) (by simpa using hpos x hx)

/-- **Skip, periodic leaf.** `P_wC > 0` on `[0, τ_b]`, so `D_wC` has no zero there. -/
theorem skip_record_leaf (w : List USym) {bp bq seg segLen : ℕ}
    (h : checkRec w true (.skip bp bq seg segLen) = true) :
    (qd : ℝ) / qn ≤ (bp : ℝ) / bq ∧ ∀ x ∈ Icc (0 : ℝ) ((bp : ℝ) / bq), DPer w x ≠ 0 := by
  obtain ⟨-, hbq, hq, hpos⟩ := checkRec_skip h
  have hbqR : (0 : ℝ) < bq := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hbq
  have hτ1 : (bp : ℝ) / bq < 1 := (div_lt_one hbqR).mpr (by exact_mod_cast hbq)
  refine ⟨hq, fun x hx => ?_⟩
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 hτ1
  have hP : 0 < polyR (theta w) x := by simpa using hpos x hx
  rw [DPer_ofReal, Complex.ofReal_ne_zero]
  exact (div_pos hP (one_sub_pow_pos hx.1 hx1 _)).ne'

/-! ### Lemma cyl for each kind of record (goal 3) -/

/-- **Lemma cyl, infinite `K`.** A passing record at a prefix `v` of `K` proves the conclusion of Theorem 1 for `K`
whenever `s(K) = 1/t₀ ≥ q₀`. -/
theorem record_inf (K : ℕ → USym) {v : List USym} (hK : ∀ i (hi : i < v.length), K i = v[i]) {r : Rec}
    (hr : checkRec v false r = true) {t0 : ℝ} (ht0 : LeastZero (DK K) t0) (hq : q0 ≤ 1 / t0) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt t0), DK K z = 0 → z = t0) ∧ analyticOrderAt (DK K) t0 = 1 := by
  cases r with
  | skip bp bq seg segLen =>
    exfalso
    obtain ⟨hq', hne⟩ := skip_record_inf K hK hr
    exact hne t0 ⟨ht0.1.le, t0_le_tau ht0.1 hq hq'⟩ ht0.2.2.1
  | cert ap aq rp rq mp mq u0 m0 u1 m1 =>
    obtain ⟨hρ0, -, -, -, huniq, hord⟩ := checkRec_cylinder v K hK hr
    obtain ⟨hτ0, hτ1, hhi, hsafe⟩ := checkRec_cert_bracket hr
    refine cyl_conclusion hρ0 huniq hord ht0 (safe_t0 ht0 hq hsafe (fun _ => ?_))
    exact bracket_zero hτ0 (DK_continuousOn K hτ1) (DK_im K) (DK_zero K)
      (DK_tail K v hK hτ0.le hτ1) hhi

/-- **Lemma cyl, periodic `w'C` in the cylinder of a prefix `v` of `w'`.** -/
theorem record_per (w' : List USym) {v : List USym} (hpre : v <+: w') {r : Rec}
    (hr : checkRec v false r = true) {t0 : ℝ} (ht0 : LeastZero (DPer w') t0) (hq : q0 ≤ 1 / t0) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt t0), DPer w' z = 0 → z = t0) ∧
      analyticOrderAt (DPer w') t0 = 1 := by
  cases r with
  | skip bp bq seg segLen =>
    exfalso
    obtain ⟨hq', hne⟩ := skip_record_per w' hpre hr
    exact hne t0 ⟨ht0.1.le, t0_le_tau ht0.1 hq hq'⟩ ht0.2.2.1
  | cert ap aq rp rq mp mq u0 m0 u1 m1 =>
    obtain ⟨hρ0, -, -, huniq, hord⟩ := checkRec_periodic v w' hpre hr
    obtain ⟨hτ0, hτ1, hhi, hsafe⟩ := checkRec_cert_bracket hr
    refine cyl_conclusion hρ0 huniq hord ht0 (safe_t0 ht0 hq hsafe (fun _ => ?_))
    exact bracket_zero hτ0 (DPer_continuousOn w' hτ1) (DPer_im w') (DPer_zero w')
      (DPer_tail w' v hpre hτ0.le hτ1) hhi

/-- **Lemma cyl, leaf version.** A passing leaf record for `wC` proves the conclusion of Theorem 1 for `wC`. -/
theorem record_leaf (w : List USym) {r : Rec} (hr : checkRec w true r = true) {t0 : ℝ}
    (ht0 : LeastZero (DPer w) t0) (hq : q0 ≤ 1 / t0) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt t0), DPer w z = 0 → z = t0) ∧ analyticOrderAt (DPer w) t0 = 1 := by
  cases r with
  | skip bp bq seg segLen =>
    exfalso
    obtain ⟨hq', hne⟩ := skip_record_leaf w hr
    exact hne t0 ⟨ht0.1.le, t0_le_tau ht0.1 hq hq'⟩ ht0.2.2.1
  | cert ap aq rp rq mp mq u0 m0 u1 m1 =>
    obtain ⟨hρ0, -, -, huniq, hord⟩ := checkRec_leaf w hr
    obtain ⟨hτ0, hτ1, hneg, hsafe⟩ := checkRec_leaf_bracket hr
    refine cyl_conclusion hρ0 huniq hord ht0 (safe_t0 ht0 hq hsafe (fun _ => ?_))
    refine ivt_zero hτ0 (DPer_continuousOn w hτ1) (DPer_im w) (DPer_zero w) ?_
    rw [DPer_ofReal, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos hneg (one_sub_pow_pos hτ0.le hτ1 _)

/-! ## Sequences that start with `L` have no `s` -/

/-- The periodic extension `(wC)^∞`. -/
def perExt (w : List USym) (i : ℕ) : USym := (w ++ [C]).getD (i % (w.length + 1)) C

theorem perExt_lt (w : List USym) {i : ℕ} (hi : i < w.length) : perExt w i = w[i] := by
  unfold perExt
  rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]
  rfl

theorem perExt_C (w : List USym) {i : ℕ} (hi : i < (w ++ [C]).length) : perExt w i = (w ++ [C])[i] := by
  unfold perExt
  have : i < w.length + 1 := by simpa using hi
  rw [Nat.mod_eq_of_lt this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem shift_gt_of_R {X : ℕ → USym} {j : ℕ} (hX0 : X 0 = L) (hXj : X j = R) :
    TwGt (fun i => X (i + j)) X :=
  ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), by simp [hX0, hXj], by simp [hX0, hXj, rank, parR]⟩

theorem DK_ne_zero_of_L (K : ℕ → USym) (hK : ∀ i, K i = L) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    DK K x ≠ 0 := by
  have hθ : ∀ k, thetaSeq K k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [thetaSeq, hK k, ih]
  have : DK K x = (1 - (x : ℂ))⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one (norm_ofReal_lt_one hx0 hx1)]
    simp [DK, powSum, hθ]
  rw [this]
  refine inv_ne_zero (sub_ne_zero.mpr ?_)
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- An admissible infinite `K` over `{L, R}` with a zero of `D_K` in `(0, 1)` starts with `R`. -/
theorem start_R_inf (K : ℕ → USym) (hKC : ∀ i, K i ≠ C) (hK : Admissible K) {t0 : ℝ}
    (ht0 : LeastZero (DK K) t0) : K 0 = R := by
  by_contra h0
  have hL0 : K 0 = L := by
    cases hk : K 0 with
    | L => rfl
    | C => exact absurd hk (hKC 0)
    | R => exact absurd hk h0
  have hall : ∀ i, K i = L := by
    intro i
    cases hk : K i with
    | L => rfl
    | C => exact absurd hk (hKC i)
    | R =>
      exfalso
      have hi : i ≠ 0 := by rintro rfl; rw [hL0] at hk; cases hk
      exact hK i (Nat.one_le_iff_ne_zero.mpr hi) (shift_gt_of_R hL0 hk)
  exact DK_ne_zero_of_L K hall ht0.1.le ht0.2.1 ht0.2.2.1

theorem polyR_theta_L_pos (w : List USym) (hw : ∀ x ∈ w, x = L) {x : ℝ} (hx : 0 < x) :
    0 < polyR (theta w) x := by
  unfold polyR
  have hK : ∀ i (hi : i < w.length), (fun _ : ℕ => L) i = w[i] := fun i hi => (hw _ (List.getElem_mem hi)).symm
  have hθ : ∀ k, thetaSeq (fun _ : ℕ => L) k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [thetaSeq, ih]
  rw [theta_length]
  refine Finset.sum_pos (fun k hk => ?_) ⟨0, by simp⟩
  rw [theta_getD w _ hK k (by simp at hk; omega), hθ]
  simp only [Int.cast_one, one_mul]
  exact pow_pos hx k

/-- An admissible periodic `wC` with a zero of `D_wC` in `(0, 1)` has `w` starting with `R`. -/
theorem start_R_per (w : List USym) (hC : ∀ x ∈ w, x ≠ C) (hadm : Admissible (perExt w)) {t0 : ℝ}
    (ht0 : LeastZero (DPer w) t0) : ∃ hw : 0 < w.length, w[0] = R := by
  by_contra hno
  have hall : ∀ x ∈ w, x = L := by
    have h0 : ∀ hw : 0 < w.length, w[0] = L := by
      intro hw
      cases hk : w[0] with
      | L => rfl
      | C => exact absurd hk (hC _ (List.getElem_mem hw))
      | R => exact absurd ⟨hw, hk⟩ hno
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    cases hk : w[j] with
    | L => rfl
    | C => exact absurd hk (hC _ (List.getElem_mem hj))
    | R =>
      exfalso
      have hw0 : 0 < w.length := by omega
      have hL0 : perExt w 0 = L := by rw [perExt_lt w hw0]; exact h0 hw0
      have hj0 : j ≠ 0 := by rintro rfl; rw [h0 hw0] at hk; cases hk
      exact hadm j (Nat.one_le_iff_ne_zero.mpr hj0) (shift_gt_of_R hL0 (by rw [perExt_lt w hj]; exact hk))
  obtain ⟨h0, h1, hD, -⟩ := ht0
  rw [DPer_ofReal, Complex.ofReal_eq_zero] at hD
  exact (div_pos (polyR_theta_L_pos w hall h0) (one_sub_pow_pos h0.le h1 _)).ne' hD

/-! ## The cover and Theorem 1 (goals 3 and 4) -/

/-- **Theorem 1 (upper part), infinite kneading sequences**, for any tree `T` that the checker accepts. -/
theorem teapot_upper_inf {T : CTree} (hT : checkCert T = true) (K : ℕ → USym) (hKC : ∀ i, K i ≠ C)
    (hK : Admissible K) {t0 : ℝ} (ht0 : LeastZero (DK K) t0) (hq : q0 ≤ 1 / t0) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt t0), DK K z = 0 → z = t0) ∧ analyticOrderAt (DK K) t0 = 1 := by
  have hK0 := start_R_inf K hKC hK ht0
  have hpre : ∀ p : List USym, p ≠ [] → (∀ i (hi : i < p.length), K i = p[i]) → prefixOk p = true :=
    fun p hne hp => prefixOk_of_admissible hK hK0 p hne hp
  have hroot : ∀ i (hi : i < [R].length), K i = [R][i] := by
    intro i hi
    have : i = 0 := by simpa using hi
    subst this; simpa using hK0
  obtain ⟨v, r, hv, hKv⟩ := walk_cover_inf K hKC hpre 200 [R] T hT hroot
  exact record_inf K hKv (checkCert_checkRec hT hv) ht0 hq

/-- **Theorem 1 (upper part), periodic kneading sequences `wC`**, for any tree `T` that the checker accepts. -/
theorem teapot_upper_per {T : CTree} (hT : checkCert T = true) (w : List USym) (hC : ∀ x ∈ w, x ≠ C)
    (hadm : Admissible (perExt w)) {t0 : ℝ} (ht0 : LeastZero (DPer w) t0) (hq : q0 ≤ 1 / t0) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt t0), DPer w z = 0 → z = t0) ∧ analyticOrderAt (DPer w) t0 = 1 := by
  obtain ⟨hw0, hwR⟩ := start_R_per w hC hadm ht0
  have hX0 : perExt w 0 = R := by rw [perExt_lt w hw0]; exact hwR
  have hpre : ∀ p : List USym, p ≠ [] → p <+: w → prefixOk p = true := by
    intro p hne hp
    refine prefixOk_of_admissible hadm hX0 p hne (fun i hi => ?_)
    rw [perExt_lt w (Nat.lt_of_lt_of_le hi hp.length_le), hp.getElem hi]
  have hleaf : leafOk w = true := leafOk_of_admissible hadm w (fun i hi => perExt_C w hi)
  have hroot : [R] <+: w := by
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw0)
    simp only [List.getElem_cons_zero] at hwR
    subst hwR
    exact ⟨ys, rfl⟩
  rcases walk_cover_per w hC hpre hleaf 200 [R] T hT hroot with ⟨v, r, hv, hvw⟩ | ⟨r, hr⟩
  · exact record_per w hvw (checkCert_checkRec hT hv) ht0 hq
  · exact record_leaf w (checkCert_checkRec hT hr) ht0 hq

/-- **Theorem 1 (upper part), stated with `s(K)`.** If the checker accepts `T`, then for every admissible infinite
kneading sequence `K` over `{L, R}` whose `D_K` has a zero in `(0, 1)` and with `s(K) ≥ q₀`, `1/s(K)` is the only zero
of `D_K` in `|t| ≤ s(K)^(-1/2)`, and it is simple. -/
theorem teapot_theorem1_inf {T : CTree} (hT : checkCert T = true) (K : ℕ → USym) (hKC : ∀ i, K i ≠ C)
    (hK : Admissible K) (hex : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ DK K x = 0) (hs : q0 ≤ sOf (DK K)) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt (1 / sOf (DK K))), DK K z = 0 → z = ((1 / sOf (DK K) : ℝ) : ℂ)) ∧
      analyticOrderAt (DK K) ((1 / sOf (DK K) : ℝ) : ℂ) = 1 := by
  have hl := leastZero_tZero (fun τ hτ => DK_continuousOn K hτ) (by rw [DK_zero]; exact one_ne_zero) hex
  have he : 1 / sOf (DK K) = tZero (DK K) := by rw [sOf, one_div_one_div]
  rw [he]
  exact teapot_upper_inf hT K hKC hK hl hs

/-- **Theorem 1 (upper part), periodic `wC`, stated with `s(wC)`.** -/
theorem teapot_theorem1_per {T : CTree} (hT : checkCert T = true) (w : List USym) (hC : ∀ x ∈ w, x ≠ C)
    (hadm : Admissible (perExt w)) (hex : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ DPer w x = 0) (hs : q0 ≤ sOf (DPer w)) :
    (∀ z ∈ closedBall (0 : ℂ) (Real.sqrt (1 / sOf (DPer w))), DPer w z = 0 →
        z = ((1 / sOf (DPer w) : ℝ) : ℂ)) ∧
      analyticOrderAt (DPer w) ((1 / sOf (DPer w) : ℝ) : ℂ) = 1 := by
  have hl := leastZero_tZero (fun τ hτ => DPer_continuousOn w hτ) (by rw [DPer_zero]; exact one_ne_zero) hex
  have he : 1 / sOf (DPer w) = tZero (DPer w) := by rw [sOf, one_div_one_div]
  rw [he]
  exact teapot_upper_per hT w hC hadm hl hs

end TeapotBridge
