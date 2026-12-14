import TeapotBridge.ArcCheck

/-!
# Part (b), discrete half: the crossing count of a closed polygon is its total turning angle over `2π`

For a closed polygon `z₀, …, z_(N-1), z₀` whose consecutive vertices satisfy `z_(j+1)/z_j ∈ slitPlane` (the turn
from one vertex to the next is less than a half turn), the principal angles `arg (z_(j+1)/z_j)` add up to
`2π` times the checker's `winding` (signed crossings of the positive real axis). The per-edge identity is
`arg (z₁/z₀) = arg (-z₁) - arg (-z₀) + 2π · cross(z₀, z₁)`; the `arg (-z)` terms telescope.
-/

open Metric Set Filter Complex
open scoped ComplexConjugate Real

namespace TeapotBridge
open TeapotUpper

/-! ## Paths -/

/-- Sum of `F` over consecutive pairs of a list. -/
def pathSum {α : Type*} (F : α → α → ℝ) : List α → ℝ
  | a :: b :: rest => F a b + pathSum F (b :: rest)
  | _ => 0

/-- `P` holds on every pair of consecutive entries. -/
def EdgesOk {α : Type*} (P : α → α → Prop) : List α → Prop
  | a :: b :: rest => P a b ∧ EdgesOk P (b :: rest)
  | _ => True

theorem pathSum_congr {α : Type*} {F G : α → α → ℝ} (P : α → α → Prop) (hFG : ∀ a b, P a b → F a b = G a b) :
    ∀ l : List α, EdgesOk P l → pathSum F l = pathSum G l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [pathSum]
    rw [hFG a b h.1, pathSum_congr P hFG (b :: rest) h.2]

theorem pathSum_add {α : Type*} (F G : α → α → ℝ) :
    ∀ l : List α, pathSum (fun a b => F a b + G a b) l = pathSum F l + pathSum G l
  | [] => by simp [pathSum]
  | [_] => by simp [pathSum]
  | a :: b :: rest => by
    simp only [pathSum]
    rw [pathSum_add F G (b :: rest)]
    ring

theorem pathSum_mul {α : Type*} (F : α → α → ℝ) (r : ℝ) :
    ∀ l : List α, pathSum (fun a b => r * F a b) l = r * pathSum F l
  | [] => by simp [pathSum]
  | [_] => by simp [pathSum]
  | a :: b :: rest => by
    simp only [pathSum]
    rw [pathSum_mul F r (b :: rest)]
    ring

theorem pathSum_telescope {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (a q : α), pathSum (fun x y => f y - f x) (a :: l ++ [q]) = f q - f a
  | [], a, q => by simp [pathSum]
  | b :: l, a, q => by
    simp only [List.cons_append, pathSum]
    have := pathSum_telescope f l b q
    simp only [List.cons_append] at this
    rw [this]; ring

theorem pathSum_append {α : Type*} (F : α → α → ℝ) :
    ∀ (l m : List α) (y : α), pathSum F (l ++ y :: m) = pathSum F (l ++ [y]) + pathSum F (y :: m)
  | [], m, y => by simp [pathSum]
  | [a], m, y => by simp [pathSum]
  | a :: b :: l, m, y => by
    simp only [List.cons_append, pathSum]
    have := pathSum_append F (b :: l) m y
    simp only [List.cons_append] at this
    rw [this]; ring

theorem EdgesOk_append {α : Type*} (P : α → α → Prop) :
    ∀ (l m : List α) (y : α), EdgesOk P (l ++ [y]) → EdgesOk P (y :: m) → EdgesOk P (l ++ y :: m)
  | [], m, y, _, h2 => by simpa using h2
  | [a], m, y, h1, h2 => by simp only [List.cons_append, List.nil_append, EdgesOk] at h1 ⊢; exact ⟨h1.1, h2⟩
  | a :: b :: l, m, y, h1, h2 => by
    simp only [List.cons_append, EdgesOk] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have := EdgesOk_append P (b :: l) m y (by simpa using h1.2) h2
    simpa using this

theorem pathSum_map {α β : Type*} (F : β → β → ℝ) (φ : α → β) :
    ∀ l : List α, pathSum F (l.map φ) = pathSum (fun a b => F (φ a) (φ b)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, pathSum]
    rw [← pathSum_map F φ (b :: rest)]
    rfl

theorem EdgesOk_map {α β : Type*} (P : β → β → Prop) (φ : α → β) :
    ∀ l : List α, EdgesOk P (l.map φ) ↔ EdgesOk (fun a b => P (φ a) (φ b)) l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    simp only [List.map_cons, EdgesOk]
    rw [← EdgesOk_map P φ (b :: rest)]
    rfl

theorem pathSum_reverse {α : Type*} (F : α → α → ℝ) :
    ∀ l : List α, pathSum F l.reverse = pathSum (fun a b => F b a) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have e : (a :: b :: rest).reverse = rest.reverse ++ b :: [a] := by simp
    rw [e, pathSum_append, ← List.reverse_cons, pathSum_reverse F (b :: rest)]
    simp only [pathSum]
    ring

theorem EdgesOk_reverse {α : Type*} (P : α → α → Prop) :
    ∀ l : List α, EdgesOk (fun a b => P b a) l → EdgesOk P l.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    have e : (a :: b :: rest).reverse = rest.reverse ++ b :: [a] := by simp
    rw [e]
    refine EdgesOk_append P _ _ _ ?_ ⟨h.1, trivial⟩
    rw [← List.reverse_cons]
    exact EdgesOk_reverse P (b :: rest) h.2

/-! ## The checker's crossing count -/

/-- The checker's crossing increment of an edge. -/
def crossInc (a b : ℤ × ℤ) : ℤ :=
  if a.2 ≤ 0 ∧ 0 < b.2 ∧ 0 < a.1 * b.2 - b.1 * a.2 then 1
  else if b.2 ≤ 0 ∧ 0 < a.2 ∧ a.1 * b.2 - b.1 * a.2 < 0 then -1 else 0

theorem winding_fold (L : List ((ℤ × ℤ) × (ℤ × ℤ))) (acc : ℤ) :
    L.foldl (fun acc pq =>
      let x0 := pq.1.1; let y0 := pq.1.2; let x1 := pq.2.1; let y1 := pq.2.2
      let cr := x0 * y1 - x1 * y0
      if decide (y0 ≤ 0) && decide (0 < y1) && decide (0 < cr) then acc + 1
      else if decide (y1 ≤ 0) && decide (0 < y0) && decide (cr < 0) then acc - 1
      else acc) acc = acc + (L.map (fun pq => crossInc pq.1 pq.2)).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons pq L ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    unfold crossInc
    split_ifs <;> ring

theorem pathSum_zip (F : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) :
    ∀ (l : List (ℤ × ℤ)) (p q : ℤ × ℤ),
      pathSum F (p :: l ++ [q]) = (((p :: l).zip (l ++ [q])).map (fun e => F e.1 e.2)).sum
  | [], p, q => by simp [pathSum]
  | b :: l, p, q => by
    simp only [List.cons_append, pathSum, List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := pathSum_zip F l b q
    simp only [List.cons_append] at this
    rw [this]

/-- `winding` as a path sum over the closed polygon `pts ++ [pts.head]`. -/
theorem winding_eq_pathSum (p : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    (winding (p :: rest) : ℝ) = pathSum (fun a b => (crossInc a b : ℝ)) (p :: rest ++ [p]) := by
  rw [pathSum_zip]
  unfold winding
  simp only [List.tail_cons, List.take_succ_cons, List.take_zero]
  rw [winding_fold, zero_add]
  push_cast
  simp [Function.comp_def]

/-! ## One edge -/

theorem int_of_two_pi_bounds {k v : ℤ} {x : ℝ} (hx : (k : ℝ) * (2 * π) = x)
    (h1 : ((v : ℝ) - 1) * (2 * π) < x) (h2 : x < ((v : ℝ) + 1) * (2 * π)) : k = v := by
  have hp : 0 < 2 * π := by positivity
  have a1 : (v : ℝ) - 1 < k := lt_of_mul_lt_mul_right (hx ▸ h1) hp.le
  have a2 : (k : ℝ) < v + 1 := lt_of_mul_lt_mul_right (hx ▸ h2) hp.le
  have b1 : v - 1 < k := by exact_mod_cast a1
  have b2 : k < v + 1 := by exact_mod_cast a2
  omega

theorem toC_re (a : ℤ × ℤ) : (toC a).re = a.1 := by simp [toC]
theorem toC_im (a : ℤ × ℤ) : (toC a).im = a.2 := by simp [toC]

/-- The per-edge identity `arg (b/a) = arg (-b) - arg (-a) + 2π · cross(a, b)`. -/
theorem arg_div_eq_cross (a b : ℤ × ℤ) (h : toC b / toC a ∈ slitPlane) :
    arg (toC b / toC a) = arg (-toC b) - arg (-toC a) + 2 * π * (crossInc a b : ℝ) := by
  have h' := mem_slitPlane_iff_arg.mp h
  have hb : toC b ≠ 0 := by intro hb; apply h'.2; rw [hb, zero_div]
  have ha : toC a ≠ 0 := by intro ha; apply h'.2; rw [ha, div_zero]
  have hang : (arg (toC b / toC a) : Real.Angle) = ((arg (-toC b) - arg (-toC a) : ℝ) : Real.Angle) := by
    rw [show toC b / toC a = (-toC b) / (-toC a) by rw [neg_div_neg_eq],
      arg_div_coe_angle (neg_ne_zero.mpr hb) (neg_ne_zero.mpr ha), Real.Angle.coe_sub]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  set δ := arg (toC b / toC a) with hδ
  set A := arg (-toC a) with hA
  set B := arg (-toC b) with hB
  set cr : ℤ := a.1 * b.2 - b.1 * a.2 with hcr
  -- the imaginary part of `b/a` has the sign of `cr`
  have hns : 0 < normSq (toC a) := normSq_pos.mpr ha
  have him : (toC b / toC a).im = (cr : ℝ) / normSq (toC a) := by
    rw [Complex.div_im, toC_re, toC_re, toC_im, toC_im, hcr]
    push_cast; ring
  have hδ1 : -π < δ := neg_pi_lt_arg _
  have hδ2 : δ < π := lt_of_le_of_ne (arg_le_pi _) h'.1
  have hA1 : -π < A := neg_pi_lt_arg _
  have hA2 : A ≤ π := arg_le_pi _
  have hB1 : -π < B := neg_pi_lt_arg _
  have hB2 : B ≤ π := arg_le_pi _
  have sA0 : a.2 ≤ 0 → 0 ≤ A := fun hy => by
    rw [hA, arg_nonneg_iff]; simp [toC_im]; exact_mod_cast hy
  have sA1 : 0 < a.2 → A < 0 := fun hy => by
    rw [hA, arg_neg_iff]; simp [toC_im]; exact_mod_cast hy
  have sB0 : b.2 ≤ 0 → 0 ≤ B := fun hy => by
    rw [hB, arg_nonneg_iff]; simp [toC_im]; exact_mod_cast hy
  have sB1 : 0 < b.2 → B < 0 := fun hy => by
    rw [hB, arg_neg_iff]; simp [toC_im]; exact_mod_cast hy
  have sD0 : 0 < cr → 0 < δ := fun hc => by
    have himp : 0 < (toC b / toC a).im := by rw [him]; exact div_pos (by exact_mod_cast hc) hns
    rcases (arg_nonneg_iff.mpr himp.le).lt_or_eq with h0 | h0
    · exact h0
    · exact absurd (arg_eq_zero_iff.mp h0.symm).2 himp.ne'
  have sD1 : cr < 0 → δ < 0 := fun hc => by
    rw [hδ, arg_neg_iff, him]; exact div_neg_of_neg_of_pos (by exact_mod_cast hc) hns
  have sD2 : cr ≤ 0 → δ ≤ 0 := fun hc => by
    rcases hc.lt_or_eq with hc | hc
    · exact (sD1 hc).le
    · have him0 : (toC b / toC a).im = 0 := by rw [him, hc]; simp
      rcases mem_slitPlane_iff.mp h with hre | hne
      · exact le_of_eq (arg_eq_zero_iff.mpr ⟨hre.le, him0⟩)
      · exact absurd him0 hne
  have sD3 : 0 ≤ cr → 0 ≤ δ := fun hc => by
    rw [hδ, arg_nonneg_iff, him]; exact div_nonneg (by exact_mod_cast hc) hns.le
  have hkR : (k : ℝ) * (2 * π) = δ - (B - A) := by rw [hk]; ring
  have hpi := Real.pi_pos
  suffices hkv : k = crossInc a b by rw [← hkv]; linarith
  unfold crossInc
  split_ifs with c1 c2
  · obtain ⟨y0, y1, hc⟩ := c1
    have := sA0 y0; have := sB1 y1; have := sD0 hc
    exact int_of_two_pi_bounds hkR (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨y1, y0, hc⟩ := c2
    have := sA1 y0; have := sB0 y1; have := sD1 hc
    exact int_of_two_pi_bounds hkR (by push_cast; linarith) (by push_cast; linarith)
  · push Not at c1 c2
    rcases le_or_gt a.2 0 with y0 | y0 <;> rcases le_or_gt b.2 0 with y1 | y1
    · have := sA0 y0; have := sB0 y1
      exact int_of_two_pi_bounds hkR (by push_cast; linarith) (by push_cast; linarith)
    · have := sA0 y0; have := sB1 y1; have := sD2 (c1 y0 y1)
      exact int_of_two_pi_bounds hkR (by push_cast; linarith) (by push_cast; linarith)
    · have := sA1 y0; have := sB0 y1; have := sD3 (c2 y1 y0)
      exact int_of_two_pi_bounds hkR (by push_cast; linarith) (by push_cast; linarith)
    · have := sA1 y0; have := sB1 y1
      exact int_of_two_pi_bounds hkR (by push_cast; linarith) (by push_cast; linarith)

/-- **Discrete winding lemma.** For a closed polygon with every turn less than a half turn, the total
principal turning angle is `2π · winding`. -/
theorem winding_arg (p : ℤ × ℤ) (rest : List (ℤ × ℤ))
    (hok : EdgesOk (fun a b => toC b / toC a ∈ slitPlane) (p :: rest ++ [p])) :
    pathSum (fun a b => arg (toC b / toC a)) (p :: rest ++ [p]) = 2 * π * winding (p :: rest) := by
  rw [pathSum_congr _ (fun a b hab => arg_div_eq_cross a b hab) _ hok, pathSum_add, pathSum_mul,
    winding_eq_pathSum]
  have ht := pathSum_telescope (fun x : ℤ × ℤ => arg (-toC x)) rest p p
  rw [ht]; ring

end TeapotBridge
