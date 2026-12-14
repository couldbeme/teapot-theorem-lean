import TeapotBridge.ArcCheck

/-!
# Soundness of the segment check `segOk` (skip records)

Goal (2) of lean-bridge3, real-axis part. A passing `segOk f bp bq N len` proves `f > 0` on `[0, bp/bq]`
(`segOk_sound`): the leaves of the parsed dyadic tree tile `[0, 1]` (`leavesOf_tiles`, reused from `ArcCheck`), on each
leaf the checker's integer inequality is `max(f(x₁), f(x₂)) > L (x₂ - x₁)` with `L = Σ k |f_k| τ^(k-1)` (`hom_eq`,
`lipNum_div`), and the mean value bound `polyOf_lipschitz` (reused) closes the leaf. The same route as
`Teapot.coverOK_sound` of the lower-bound file, but for the upper checker's own arithmetic (`hom`, `lipNum`, dyadic
leaves), so it is proved afresh here.

Also: `polyR_gcoef`, the checker's `gcoef th` is `g_w(t) = (1 - t) Q_w(t) - t^(d+1)`; `hom_eq`, the homogeneous
evaluation `hom c X Y = Y^(|c|-1) c(X/Y)`; `checkRec_skip`, what a passing skip record states.
-/

namespace TeapotBridge
open TeapotUpper Metric Set

/-- The real polynomial `Σ c_k x^k`. -/
noncomputable def polyR (c : List ℤ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range c.length, ((c.getD k 0 : ℤ) : ℝ) * x ^ k

theorem polyOf_ofReal (c : List ℤ) (x : ℝ) : polyOf c (x : ℂ) = (polyR c x : ℂ) := by
  simp [polyOf, polyR]

theorem polyR_nil (x : ℝ) : polyR [] x = 0 := by simp [polyR]

theorem polyR_cons (a : ℤ) (l : List ℤ) (x : ℝ) : polyR (a :: l) x = a + x * polyR l x := by
  have h := polyOf_cons a l (x : ℂ)
  rw [polyOf_ofReal, polyOf_ofReal] at h
  exact_mod_cast h

theorem continuous_polyR (c : List ℤ) : Continuous (polyR c) := by
  unfold polyR; fun_prop

/-- The checker's homogeneous evaluation: `Y · hom c X Y = Y^|c| · c(X/Y)`. -/
theorem hom_eq (c : List ℤ) (X : ℤ) (Y : ℕ) (hY : 0 < Y) :
    (Y : ℝ) * (hom c X Y : ℝ) = (Y : ℝ) ^ c.length * polyR c ((X : ℝ) / Y) := by
  have hY' : (Y : ℝ) ≠ 0 := by positivity
  induction c with
  | nil => simp [hom, polyR_nil]
  | cons a cs ih =>
    simp only [hom, polyR_cons, List.length_cons]
    push_cast
    have e : (Y : ℝ) * (a * (Y : ℝ) ^ cs.length + X * hom cs X Y) =
        a * (Y : ℝ) ^ (cs.length + 1) + X * ((Y : ℝ) * hom cs X Y) := by ring
    rw [e, ih, pow_succ]
    field_simp

/-- `hom c X Y = Y^n c(X/Y)` for `|c| = n + 1`. -/
theorem hom_eq' (c : List ℤ) (X : ℤ) (Y : ℕ) (hY : 0 < Y) {n : ℕ} (hn : c.length = n + 1) :
    (hom c X Y : ℝ) = (Y : ℝ) ^ n * polyR c ((X : ℝ) / Y) := by
  have h := hom_eq c X Y hY
  have hY' : (Y : ℝ) ≠ 0 := by positivity
  rw [hn, pow_succ] at h
  have : (Y : ℝ) * (hom c X Y : ℝ) = (Y : ℝ) * ((Y : ℝ) ^ n * polyR c ((X : ℝ) / Y)) := by rw [h]; ring
  exact mul_left_cancel₀ hY' this

/-! ## `gcoef` is `g_w` -/

theorem polyR_gtail (x : ℝ) : ∀ (a : ℤ) (l : List ℤ),
    polyR (List.zipWith (fun x y => x - y) l (a :: l) ++ [-((a :: l).getLast?.getD 0) - 1]) x =
      -a + (1 - x) * polyR l x - x ^ l.length
  | a, [] => by simp [polyR_cons, polyR_nil]
  | a, b :: l => by
    rw [List.zipWith_cons_cons, List.cons_append, polyR_cons, List.getLast?_cons_cons, polyR_gtail x b l,
      polyR_cons]
    push_cast
    simp only [List.length_cons]
    ring

/-- `gcoef th` has the polynomial `g(t) = (1 - t) Q(t) - t^|th|` (`|th| = d + 1`). -/
theorem polyR_gcoef (th : List ℤ) (hth : th ≠ []) (x : ℝ) :
    polyR (gcoef th) x = (1 - x) * polyR th x - x ^ th.length := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hth
  simp only [gcoef, List.tail_cons, List.cons_append, polyR_cons, polyR_gtail, List.length_cons]
  ring

/-! ## Tiles -/

theorem Tiles_bounds : ∀ (l : List (ℕ × ℕ)) (a b : ℝ), Tiles l a b → ∀ Di ∈ l, a ≤ leafL Di ∧ leafR Di ≤ b
  | [], _, _, _, _, h => by simp at h
  | Di :: rest, a, b, h, Dj, hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨h.1.le, Tiles_le rest _ _ h.2⟩
    · have h2 := Tiles_bounds rest _ _ h.2 Dj hj
      have h3 := leafL_lt_leafR Di
      exact ⟨by rw [h.1]; linarith [h2.1], h2.2⟩

theorem Tiles_mem : ∀ (l : List (ℕ × ℕ)) (a b : ℝ), Tiles l a b → l ≠ [] →
    ∀ u ∈ Icc a b, ∃ Di ∈ l, u ∈ Icc (leafL Di) (leafR Di)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | Di :: rest, a, b, h, _, u, hu => by
    by_cases hle : u ≤ leafR Di
    · exact ⟨Di, List.mem_cons_self .., by rw [← h.1]; exact hu.1, hle⟩
    · have hne : rest ≠ [] := by
        rintro rfl
        simp only [Tiles] at h
        exact hle (h.2 ▸ hu.2)
      obtain ⟨Dj, hj, hu'⟩ := Tiles_mem rest _ b h.2 hne u ⟨le_of_lt (not_le.mp hle), hu.2⟩
      exact ⟨Dj, List.mem_cons_of_mem _ hj, hu'⟩

/-! ## `segOk` -/

/-- **Segment soundness.** A passing `segOk f bp bq N len` proves `f > 0` on `[0, bp/bq]`. -/
theorem segOk_sound {f : List ℤ} {bp bq N len : ℕ} (hbq : 0 < bq) (h : segOk f bp bq N len = true) :
    ∀ x ∈ Icc (0 : ℝ) ((bp : ℝ) / bq), 0 < polyR f x := by
  unfold segOk at h
  split at h
  · simp at h
  · rename_i ls hls
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hn, hall⟩ := h
    set n := f.length - 1 with hn_def
    have hlen : f.length = n + 1 := by omega
    set τ : ℝ := (bp : ℝ) / bq with hτ
    have hτ0 : 0 ≤ τ := by positivity
    have hbqR : (0 : ℝ) < bq := by exact_mod_cast hbq
    intro x hx
    have htiles := leavesOf_tiles hls
    have hne := Tiles_ne_nil htiles
    -- write `x = τ u`, `u ∈ [0, 1]`
    obtain ⟨u, hu, hxu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, x = τ * u := by
      rcases eq_or_lt_of_le hτ0 with h0 | h0
      · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
        have : x = 0 := le_antisymm (h0 ▸ hx.2) hx.1
        rw [this, ← h0]; ring
      · refine ⟨x / τ, ⟨div_nonneg hx.1 h0.le, (div_le_one h0).mpr hx.2⟩, ?_⟩
        field_simp
    obtain ⟨Di, hDi, huDi⟩ := Tiles_mem ls 0 1 htiles hne u hu
    have hb := Tiles_bounds ls 0 1 htiles Di hDi
    have hineq := hall Di hDi
    obtain ⟨D, i⟩ := Di
    -- the two ends
    set Y : ℕ := bq * 2 ^ D with hY
    have hY0 : 0 < Y := by positivity
    have hYR : (0 : ℝ) < Y := by exact_mod_cast hY0
    set x₁ := τ * leafL (D, i) with hx₁
    set x₂ := τ * leafR (D, i) with hx₂
    have e1 : (((bp * i : ℕ) : ℤ) : ℝ) / (Y : ℝ) = x₁ := by
      simp only [hx₁, hτ, leafL, hY]; push_cast; field_simp
    have e2 : (((bp * (i + 1) : ℕ) : ℤ) : ℝ) / (Y : ℝ) = x₂ := by
      simp only [hx₂, hτ, leafR, hY]; push_cast; field_simp
    have hH1 : (hom f ((bp * i : ℕ) : ℤ) Y : ℝ) = (Y : ℝ) ^ n * polyR f x₁ := by
      rw [hom_eq' f _ Y hY0 hlen, e1]
    have hH2 : (hom f ((bp * (i + 1) : ℕ) : ℤ) Y : ℝ) = (Y : ℝ) ^ n * polyR f x₂ := by
      rw [hom_eq' f _ Y hY0 hlen, e2]
    set M := max (polyR f x₁) (polyR f x₂) with hM
    have hineqR : ((lipNum f bp bq * bp * Y ^ (n - 1) : ℕ) : ℝ) <
        (max (hom f ((bp * i : ℕ) : ℤ) Y : ℝ) (hom f ((bp * (i + 1) : ℕ) : ℤ) Y : ℝ)) * ((bq ^ n : ℕ) : ℝ) := by
      have := (Int.cast_lt (R := ℝ)).mpr hineq
      push_cast at this ⊢
      exact this
    rw [hH1, hH2, ← mul_max_of_nonneg _ _ (by positivity)] at hineqR
    -- `L (x₂ - x₁) < M`
    set L := lipC f τ with hL
    have hLeq : L = (lipNum f bp bq : ℝ) / (bq : ℝ) ^ n := by
      rw [hL, hτ, ← lipNum_div f hbq, hn_def]
    have hL0 : 0 ≤ L := by rw [hLeq]; positivity
    have hwidth : x₂ - x₁ = (bp : ℝ) / Y := by
      simp only [hx₁, hx₂, hτ, leafL, leafR, hY]; push_cast; field_simp; ring
    have hLM : L * (x₂ - x₁) < M := by
      rw [hLeq, hwidth]
      push_cast at hineqR
      have hYn : (Y : ℝ) ^ n = (Y : ℝ) ^ (n - 1) * Y := by
        rw [← pow_succ]; congr 1; omega
      rw [hYn] at hineqR
      have hpos : 0 < (bq : ℝ) ^ n * (Y : ℝ) := by positivity
      rw [div_mul_div_comm, div_lt_iff₀ hpos]
      have hpos2 : 0 < (Y : ℝ) ^ (n - 1) := by positivity
      nlinarith [hineqR]
    -- the point `x` lies in `[x₁, x₂] ⊆ [0, τ]`
    have hxin : x ∈ Icc x₁ x₂ := by
      rw [hxu]
      exact ⟨mul_le_mul_of_nonneg_left huDi.1 hτ0, mul_le_mul_of_nonneg_left huDi.2 hτ0⟩
    have hball : ∀ y ∈ Icc x₁ x₂, (y : ℂ) ∈ closedBall (0 : ℂ) τ := by
      intro y hy
      have hy0 : 0 ≤ y := le_trans (by simp only [hx₁]; exact mul_nonneg hτ0 hb.1) hy.1
      have hyτ : y ≤ τ := le_trans hy.2 (by simp only [hx₂]; nlinarith [hb.2])
      simp [Complex.norm_real, abs_of_nonneg hy0, hyτ]
    have hlip : ∀ y z, y ∈ Icc x₁ x₂ → z ∈ Icc x₁ x₂ → |polyR f y - polyR f z| ≤ L * (x₂ - x₁) := by
      intro y z hy hz
      have h1 := polyOf_lipschitz f (hball z hz) (hball y hy)
      rw [polyOf_ofReal, polyOf_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
    have hx₁in : x₁ ∈ Icc x₁ x₂ := ⟨le_refl _, hxin.1.trans hxin.2⟩
    have hx₂in : x₂ ∈ Icc x₁ x₂ := ⟨hxin.1.trans hxin.2, le_refl _⟩
    rcases max_choice (polyR f x₁) (polyR f x₂) with hm | hm
    · have := hlip x x₁ hxin hx₁in
      rw [abs_le] at this
      rw [hM, hm] at hLM
      linarith [this.1]
    · have := hlip x x₂ hxin hx₂in
      rw [abs_le] at this
      rw [hM, hm] at hLM
      linarith [this.1]

/-- What a passing skip record states: `0 < τ_b < 1`, `τ_b q₀ ≥ 1`, and the checked polynomial (`P_wC` for a leaf,
`g_w` otherwise) is positive on `[0, τ_b]`. -/
theorem checkRec_skip {w : List USym} {leaf : Bool} {bp bq seg segLen : ℕ}
    (h : checkRec w leaf (.skip bp bq seg segLen) = true) :
    0 < bp ∧ bp < bq ∧ (qd : ℝ) / qn ≤ (bp : ℝ) / bq ∧
      ∀ x ∈ Icc (0 : ℝ) ((bp : ℝ) / bq), 0 < polyR (if leaf then theta w else gcoef (theta w)) x := by
  simp only [checkRec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hbq : 0 < bq := lt_of_le_of_lt (Nat.zero_le _) h2
  refine ⟨h1, h2, ?_, segOk_sound hbq h4⟩
  have hqn : (0 : ℝ) < qn := by norm_num [qn]
  have hbqR : (0 : ℝ) < bq := by exact_mod_cast hbq
  rw [div_le_div_iff₀ hqn hbqR]
  exact_mod_cast (by linarith [h3] : qd * bq ≤ bp * qn)

end TeapotBridge
