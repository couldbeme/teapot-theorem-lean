import TeapotBridge.UpperCore

/-!
# The walk: a passing `checkCert` checks every record, and its tree covers every admissible word

Goal (1) of lean-bridge3 and the combinatorial half of goal (3).

* `TermAt w T v b r`: the record `r` sits in the tree `T` (rooted at the word `w`) at the word `v`; `b = false` for a
  terminal cylinder record (`.node r`), `b = true` for the periodic-leaf record of a split node.
* `walk_checkRec`: if `walk n w T = true`, every record of the tree passes `checkRec` (induction over `TermAt`).
* `TwGt`, `Admissible`: the twisted order on letter sequences and Definition 1 of the paper (`σ^k(X) ≤ X`, `k ≥ 1`).
* `gtAtDiff_sound`, `prefixOk_of_admissible`, `leafOk_of_admissible`: the checker's prefix test and leaf test never
  drop a prefix of an admissible sequence.
* `walk_cover_inf`, `walk_cover_per`: by induction on the fuel, the walk reaches a terminal record for a prefix of
  every infinite admissible `K` that starts with the root, and for a periodic `w'C` either a terminal record at a
  prefix of `w'` or the leaf record at `w'` itself.
-/

namespace TeapotBridge
open TeapotUpper USym

/-! ## Records of a tree -/

/-- The children list the walk pairs with the kids of a split node at `w`. -/
def expKids (w : List USym) : List (List USym) := [w ++ [R], w ++ [L]].filter prefixOk

/-- `TermAt w T v b r`: the record `r` is in the tree `T` rooted at `w`, at the word `v` (`b = true`: the periodic
leaf `vC`). -/
inductive TermAt : List USym → CTree → List USym → Bool → Rec → Prop
  | node (w : List USym) (r : Rec) : TermAt w (.node r) w false r
  | leaf (w : List USym) (r : Rec) (kids : List CTree) : TermAt w (.split (some r) kids) w true r
  | kid (w : List USym) (lf : Option Rec) (kids : List CTree) (w' : List USym) (T' : CTree) (v : List USym)
      (b : Bool) (r : Rec) :
      (w', T') ∈ (expKids w).zip kids → TermAt w' T' v b r → TermAt w (.split lf kids) v b r

theorem walk_split {n : ℕ} {w : List USym} {lf : Option Rec} {kids : List CTree}
    (h : walk (n + 1) w (.split lf kids) = true) :
    (∀ r, lf = some r → checkRec w true r = true) ∧ (leafOk w = true → lf ≠ none) ∧
    (expKids w).length = kids.length ∧ ∀ wk ∈ (expKids w).zip kids, walk n wk.1 wk.2 = true := by
  simp only [walk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, h2, h3⟩
  · intro r hr
    subst hr
    revert h1
    cases leafOk w <;> simp
  · intro hl hn
    subst hn
    rw [hl] at h1
    simp at h1

/-- **Goal (1).** If the walk passes, every record of the tree passes `checkRec`. -/
theorem walk_checkRec {w : List USym} {T : CTree} {v : List USym} {b : Bool} {r : Rec}
    (hT : TermAt w T v b r) : ∀ n, walk n w T = true → checkRec v b r = true := by
  induction hT with
  | node w r =>
    intro n h
    cases n with
    | zero => simp [walk] at h
    | succ n => simpa [walk] using h
  | leaf w r kids =>
    intro n h
    cases n with
    | zero => simp [walk] at h
    | succ n => exact (walk_split h).1 r rfl
  | kid w lf kids w' T' v b r hmem _ ih =>
    intro n h
    cases n with
    | zero => simp [walk] at h
    | succ n => exact ih n ((walk_split h).2.2.2 _ hmem)

/-- **Goal (1), root form.** `checkCert T = true` implies `checkRec v b r = true` for every record of `T`. -/
theorem checkCert_checkRec {T : CTree} (hT : checkCert T = true) {v : List USym} {b : Bool} {r : Rec}
    (hr : TermAt [R] T v b r) : checkRec v b r = true :=
  walk_checkRec hr 200 hT

/-- Every record sits at an extension of the root word. -/
theorem TermAt_prefix {w : List USym} {T : CTree} {v : List USym} {b : Bool} {r : Rec}
    (hT : TermAt w T v b r) : w <+: v := by
  induction hT with
  | node w r => exact List.prefix_refl w
  | leaf w r kids => exact List.prefix_refl w
  | kid w lf kids w' T' v b r hmem _ ih =>
    have hw' : w' ∈ expKids w := (List.of_mem_zip hmem).1
    simp only [expKids, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw'.1 with rfl | rfl
    · exact (List.prefix_append w [R]).trans ih
    · exact (List.prefix_append w [L]).trans ih

/-! ## The twisted order and Definition 1 -/

/-- Parity of the number of `R` among `X 0, ..., X (n-1)`. -/
def parR (X : ℕ → USym) : ℕ → Bool
  | 0 => false
  | n + 1 => parR X n ^^ (X n == R)

theorem parR_succ' (X : ℕ → USym) : ∀ n, parR X (n + 1) = ((X 0 == R) ^^ parR (fun i => X (i + 1)) n)
  | 0 => by simp [parR]
  | n + 1 => by
    rw [parR, parR_succ' X n, parR]
    simp

/-- The twisted order: `a > b` if at the first difference `n`, `a n > b n` in `L < C < R`, with the comparison
reversed when `a 0, ..., a (n-1)` (= `b 0, ..., b (n-1)`) contains an odd number of `R`. -/
def TwGt (a b : ℕ → USym) : Prop :=
  ∃ n, (∀ i < n, a i = b i) ∧ a n ≠ b n ∧ (decide (rank (b n) < rank (a n)) != parR a n) = true

/-- Definition 1 for a letter sequence `X` (infinite, or the periodic extension of `wC`): `σ^k(X) ≤ X` in the twisted
order for every `k ≥ 1`. -/
def Admissible (X : ℕ → USym) : Prop := ∀ k, 1 ≤ k → ¬ TwGt (fun i => X (i + k)) X

/-- If the checker decides `xs > ys` at their first difference, the same holds for any sequences extending them. -/
theorem gtAtDiff_sound : ∀ (xs ys : List USym) (odd : Bool) (a b : ℕ → USym),
    (∀ i (hi : i < xs.length), a i = xs[i]) → (∀ i (hi : i < ys.length), b i = ys[i]) →
    gtAtDiff xs ys odd = some true →
    ∃ n, (∀ i < n, a i = b i) ∧ a n ≠ b n ∧ (decide (rank (b n) < rank (a n)) != (odd ^^ parR a n)) = true
  | [], _, _, _, _, _, _, h => by simp [gtAtDiff] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [gtAtDiff] at h
  | x :: xs, y :: ys, odd, a, b, ha, hb, h => by
    have ha0 : a 0 = x := ha 0 (by simp)
    have hb0 : b 0 = y := hb 0 (by simp)
    by_cases hxy : x = y
    · subst hxy
      simp only [gtAtDiff] at h
      obtain ⟨n, h1, h2, h3⟩ := gtAtDiff_sound xs ys (odd ^^ (x == R)) (fun i => a (i + 1)) (fun i => b (i + 1))
        (fun i hi => by have := ha (i + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)
        (fun i hi => by have := hb (i + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this) h
      refine ⟨n + 1, fun i hi => ?_, h2, ?_⟩
      · cases i with
        | zero => rw [ha0, hb0]
        | succ i => exact h1 i (by omega)
      · rw [parR_succ', ha0]
        simpa [Bool.xor_assoc] using h3
    · simp only [gtAtDiff, if_neg hxy, Option.some.injEq] at h
      refine ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), by rw [ha0, hb0]; exact hxy, ?_⟩
      rw [ha0, hb0]
      simpa [parR] using h

/-- A word all of whose shifts pass inside the word, when it is a prefix of an admissible sequence. -/
theorem shifts_ok_of_admissible {X : ℕ → USym} (hX : Admissible X) (p : List USym)
    (hp : ∀ i (hi : i < p.length), X i = p[i]) :
    (List.range p.length).all (fun k => k == 0 || gtAtDiff (p.drop k) p false != some true) = true := by
  rw [List.all_eq_true]
  intro k hk
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkl : k < p.length := List.mem_range.mp hk
    simp only [Bool.or_eq_true, beq_iff_eq, hk0, false_or, bne_iff_ne, ne_eq]
    intro hgt
    apply hX k hk1
    obtain ⟨n, h1, h2, h3⟩ := gtAtDiff_sound (p.drop k) p false (fun i => X (i + k)) X
      (fun i hi => by
        rw [List.getElem_drop]
        have := hp (k + i) (by simp at hi; omega)
        rw [add_comm i k]; exact this) hp hgt
    exact ⟨n, h1, h2, by simpa using h3⟩

theorem prefixOk_of_admissible {X : ℕ → USym} (hX : Admissible X) (hX0 : X 0 = R) (p : List USym)
    (hne : p ≠ []) (hp : ∀ i (hi : i < p.length), X i = p[i]) : prefixOk p = true := by
  unfold prefixOk
  rw [Bool.and_eq_true]
  refine ⟨?_, shifts_ok_of_admissible hX p hp⟩
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
  have := hp 0 (by simp)
  simp only [List.getElem_cons_zero] at this
  simp [← this, hX0]

theorem leafOk_of_admissible {X : ℕ → USym} (hX : Admissible X) (w : List USym)
    (hp : ∀ i (hi : i < (w ++ [C]).length), X i = (w ++ [C])[i]) : leafOk w = true := by
  unfold leafOk
  exact shifts_ok_of_admissible hX (w ++ [C]) hp

/-! ## The cover -/

theorem exists_mem_zip {α β : Type*} {l1 : List α} {l2 : List β} (hlen : l1.length = l2.length) {a : α}
    (ha : a ∈ l1) : ∃ b, (a, b) ∈ l1.zip l2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨l2[i]'(hlen ▸ hi), ?_⟩
  have : (l1.zip l2)[i]'(by simp [hlen] at hi ⊢; omega) = (l1[i], l2[i]'(hlen ▸ hi)) := List.getElem_zip
  rw [← this]
  exact List.getElem_mem _

theorem mem_expKids {w : List USym} {x : USym} (hx : x ≠ C) (hok : prefixOk (w ++ [x]) = true) :
    w ++ [x] ∈ expKids w := by
  simp only [expKids, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, hok⟩
  cases x with
  | L => exact Or.inr rfl
  | C => exact absurd rfl hx
  | R => exact Or.inl rfl

/-- **Cover, infinite sequences.** If the walk passes from `w` and `K` begins with `w`, has no letter `C` and all its
nonempty prefixes pass `prefixOk`, then the tree has a terminal cylinder record at some prefix `v` of `K`. -/
theorem walk_cover_inf (K : ℕ → USym) (hKC : ∀ i, K i ≠ C)
    (hpre : ∀ p : List USym, p ≠ [] → (∀ i (hi : i < p.length), K i = p[i]) → prefixOk p = true) :
    ∀ (n : ℕ) (w : List USym) (T : CTree), walk n w T = true → (∀ i (hi : i < w.length), K i = w[i]) →
      ∃ v r, TermAt w T v false r ∧ ∀ i (hi : i < v.length), K i = v[i] := by
  intro n
  induction n with
  | zero => intro w T h; simp [walk] at h
  | succ n ih =>
    intro w T h hw
    cases T with
    | node r => exact ⟨w, r, TermAt.node w r, hw⟩
    | split lf kids =>
      obtain ⟨_, _, hlen, hall⟩ := walk_split h
      set x := K w.length
      have hw' : ∀ i (hi : i < (w ++ [x]).length), K i = (w ++ [x])[i] := by
        intro i hi
        rw [List.getElem_append]
        split_ifs with h1
        · exact hw i h1
        · simp at hi; simp [x, show i = w.length by omega]
      have hmem := mem_expKids (hKC _) (hpre _ (by simp) hw')
      obtain ⟨T', hT'⟩ := exists_mem_zip hlen hmem
      obtain ⟨v, r, hv, hKv⟩ := ih _ _ (hall _ hT') hw'
      exact ⟨v, r, TermAt.kid w lf kids _ T' v false r hT' hv, hKv⟩

/-- **Cover, periodic words.** If the walk passes from `w`, `w <+: w'`, `w'` has no `C`, every nonempty prefix of
`w'` passes `prefixOk`, and `leafOk w'`, then the tree has a terminal cylinder record at a prefix of `w'`, or the
leaf record of the split node `w'`. -/
theorem walk_cover_per (w' : List USym) (hC : ∀ x ∈ w', x ≠ C)
    (hpre : ∀ p : List USym, p ≠ [] → p <+: w' → prefixOk p = true) (hleaf : leafOk w' = true) :
    ∀ (n : ℕ) (w : List USym) (T : CTree), walk n w T = true → w <+: w' →
      (∃ v r, TermAt w T v false r ∧ v <+: w') ∨ ∃ r, TermAt w T w' true r := by
  intro n
  induction n with
  | zero => intro w T h; simp [walk] at h
  | succ n ih =>
    intro w T h hw
    cases T with
    | node r => exact Or.inl ⟨w, r, TermAt.node w r, hw⟩
    | split lf kids =>
      obtain ⟨_, hleafPart, hlen, hall⟩ := walk_split h
      by_cases heq : w.length = w'.length
      · have hww : w = w' := hw.eq_of_length heq
        subst hww
        right
        cases lf with
        | none => exact absurd rfl (hleafPart hleaf)
        | some r => exact ⟨r, TermAt.leaf w r kids⟩
      · have hlt : w.length < w'.length := lt_of_le_of_ne hw.length_le heq
        set x := w'[w.length]
        have hpx : w ++ [x] <+: w' := by
          obtain ⟨s, hs⟩ := hw
          subst hs
          have hs0 : s ≠ [] := by rintro rfl; simp at heq
          obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hs0
          have hx : x = y := by simp [x]
          rw [hx]
          exact ⟨ys, by simp⟩
        have hmem := mem_expKids (hC x (List.getElem_mem _)) (hpre _ (by simp) hpx)
        obtain ⟨T', hT'⟩ := exists_mem_zip hlen hmem
        rcases ih _ _ (hall _ hT') hpx with ⟨v, r, hv, hvw⟩ | ⟨r, hr⟩
        · exact Or.inl ⟨v, r, TermAt.kid w lf kids _ T' v false r hT' hv, hvw⟩
        · exact Or.inr ⟨r, TermAt.kid w lf kids _ T' w' true r hT' hr⟩

end TeapotBridge
