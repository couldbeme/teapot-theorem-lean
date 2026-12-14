import KC.B01
import KC.B02
import KC.B03
import KC.B04
import KC.B05
import KC.B06
import KC.B07
import KC.B08
import KC.B09
import KC.B10
import KC.B11

namespace TeapotUpper
open USym
set_option maxHeartbeats 0

/-! Generic lemmas: a passing walk from per-record facts. -/
theorem walk_node_of {n : ℕ} {w : List USym} {r : Rec} (h : checkRec w false r = true) :
    walk (n + 1) w (.node r) = true := by
  simp [walk, h]

theorem walk_split_some {n : ℕ} {w : List USym} {r : Rec} {kids : List CTree} {ws : List (List USym)}
    (hl : leafOk w = true) (hr : checkRec w true r = true)
    (he : [w ++ [R], w ++ [L]].filter prefixOk = ws) (hlen : ws.length = kids.length)
    (hk : (ws.zip kids).all (fun wk => walk n wk.1 wk.2) = true) :
    walk (n + 1) w (.split (some r) kids) = true := by
  simp only [walk, hl, hr, he, hlen, hk, decide_true, Bool.and_self]

theorem walk_split_none {n : ℕ} {w : List USym} {kids : List CTree} {ws : List (List USym)}
    (hl : leafOk w = false)
    (he : [w ++ [R], w ++ [L]].filter prefixOk = ws) (hlen : ws.length = kids.length)
    (hk : (ws.zip kids).all (fun wk => walk n wk.1 wk.2) = true) :
    walk (n + 1) w (.split none kids) = true := by
  simp only [walk, hl, he, hlen, hk, decide_true, Bool.and_self, Bool.true_and]

theorem all0 {n : ℕ} : (([] : List (List USym)).zip ([] : List CTree)).all (fun wk => walk n wk.1 wk.2) = true := rfl
theorem all1 {n : ℕ} {w1 : List USym} {k1 : CTree} (h1 : walk n w1 k1 = true) :
    ([w1].zip [k1]).all (fun wk => walk n wk.1 wk.2) = true := by simp [h1]
theorem all2 {n : ℕ} {w1 w2 : List USym} {k1 k2 : CTree} (h1 : walk n w1 k1 = true) (h2 : walk n w2 k2 = true) :
    ([w1, w2].zip [k1, k2]).all (fun wk => walk n wk.1 wk.2) = true := by simp [h1, h2]

theorem W_c_0 : walk 197 [R, R, R, R] c_0 = true :=
  walk_node_of rec_c_0

theorem W_c_1 : walk 198 [R, R, R] c_1 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_0)

theorem W_c_2 : walk 199 [R, R] c_2 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_1)

theorem W_c_3 : walk 194 [R, L, R, R, R, R, R] c_3 = true :=
  walk_node_of rec_c_3

theorem W_c_4 : walk 191 [R, L, R, R, R, R, L, R, R, R] c_4 = true :=
  walk_node_of rec_c_4

theorem W_c_5 : walk 192 [R, L, R, R, R, R, L, R, R] c_5 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_4)

theorem W_c_6 : walk 192 [R, L, R, R, R, R, L, R, L] c_6 = true :=
  walk_node_of rec_c_6

theorem W_c_7 : walk 193 [R, L, R, R, R, R, L, R] c_7 = true :=
  walk_split_some (by decide +kernel) rec_c_7 (by decide +kernel) rfl (all2 W_c_5 W_c_6)

theorem W_c_8 : walk 194 [R, L, R, R, R, R, L] c_8 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_7)

theorem W_c_9 : walk 195 [R, L, R, R, R, R] c_9 = true :=
  walk_split_some (by decide +kernel) rec_c_9 (by decide +kernel) rfl (all2 W_c_3 W_c_8)

theorem W_c_10 : walk 195 [R, L, R, R, R, L] c_10 = true :=
  walk_node_of rec_c_10

theorem W_c_11 : walk 196 [R, L, R, R, R] c_11 = true :=
  walk_split_some (by decide +kernel) rec_c_11 (by decide +kernel) rfl (all2 W_c_9 W_c_10)

theorem W_c_12 : walk 186 [R, L, R, R, L, R, R, R, R, R, R, R, R, R, R] c_12 = true :=
  walk_node_of rec_c_12

theorem W_c_13 : walk 186 [R, L, R, R, L, R, R, R, R, R, R, R, R, R, L] c_13 = true :=
  walk_node_of rec_c_13

theorem W_c_14 : walk 187 [R, L, R, R, L, R, R, R, R, R, R, R, R, R] c_14 = true :=
  walk_split_some (by decide +kernel) rec_c_14 (by decide +kernel) rfl (all2 W_c_12 W_c_13)

theorem W_c_15 : walk 187 [R, L, R, R, L, R, R, R, R, R, R, R, R, L] c_15 = true :=
  walk_node_of rec_c_15

theorem W_c_16 : walk 188 [R, L, R, R, L, R, R, R, R, R, R, R, R] c_16 = true :=
  walk_split_some (by decide +kernel) rec_c_16 (by decide +kernel) rfl (all2 W_c_14 W_c_15)

theorem W_c_17 : walk 187 [R, L, R, R, L, R, R, R, R, R, R, R, L, R] c_17 = true :=
  walk_node_of rec_c_17

theorem W_c_18 : walk 188 [R, L, R, R, L, R, R, R, R, R, R, R, L] c_18 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_17)

theorem W_c_19 : walk 189 [R, L, R, R, L, R, R, R, R, R, R, R] c_19 = true :=
  walk_split_some (by decide +kernel) rec_c_19 (by decide +kernel) rfl (all2 W_c_16 W_c_18)

theorem W_c_20 : walk 189 [R, L, R, R, L, R, R, R, R, R, R, L] c_20 = true :=
  walk_node_of rec_c_20

theorem W_c_21 : walk 190 [R, L, R, R, L, R, R, R, R, R, R] c_21 = true :=
  walk_split_some (by decide +kernel) rec_c_21 (by decide +kernel) rfl (all2 W_c_19 W_c_20)

theorem W_c_22 : walk 189 [R, L, R, R, L, R, R, R, R, R, L, R] c_22 = true :=
  walk_node_of rec_c_22

theorem W_c_23 : walk 190 [R, L, R, R, L, R, R, R, R, R, L] c_23 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_22)

theorem W_c_24 : walk 191 [R, L, R, R, L, R, R, R, R, R] c_24 = true :=
  walk_split_some (by decide +kernel) rec_c_24 (by decide +kernel) rfl (all2 W_c_21 W_c_23)

theorem W_c_25 : walk 191 [R, L, R, R, L, R, R, R, R, L] c_25 = true :=
  walk_node_of rec_c_25

theorem W_c_26 : walk 192 [R, L, R, R, L, R, R, R, R] c_26 = true :=
  walk_split_some (by decide +kernel) rec_c_26 (by decide +kernel) rfl (all2 W_c_24 W_c_25)

theorem W_c_27 : walk 189 [R, L, R, R, L, R, R, R, L, R, R, R] c_27 = true :=
  walk_node_of rec_c_27

theorem W_c_28 : walk 188 [R, L, R, R, L, R, R, R, L, R, R, L, R] c_28 = true :=
  walk_node_of rec_c_28

theorem W_c_29 : walk 189 [R, L, R, R, L, R, R, R, L, R, R, L] c_29 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_28)

theorem W_c_30 : walk 190 [R, L, R, R, L, R, R, R, L, R, R] c_30 = true :=
  walk_split_some (by decide +kernel) rec_c_30 (by decide +kernel) rfl (all2 W_c_27 W_c_29)

theorem W_c_31 : walk 190 [R, L, R, R, L, R, R, R, L, R, L] c_31 = true :=
  walk_node_of rec_c_31

theorem W_c_32 : walk 191 [R, L, R, R, L, R, R, R, L, R] c_32 = true :=
  walk_split_some (by decide +kernel) rec_c_32 (by decide +kernel) rfl (all2 W_c_30 W_c_31)

theorem W_c_33 : walk 192 [R, L, R, R, L, R, R, R, L] c_33 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_32)

theorem W_c_34 : walk 193 [R, L, R, R, L, R, R, R] c_34 = true :=
  walk_split_some (by decide +kernel) rec_c_34 (by decide +kernel) rfl (all2 W_c_26 W_c_33)

theorem W_c_35 : walk 193 [R, L, R, R, L, R, R, L] c_35 = true :=
  walk_node_of rec_c_35

theorem W_c_36 : walk 194 [R, L, R, R, L, R, R] c_36 = true :=
  walk_split_some (by decide +kernel) rec_c_36 (by decide +kernel) rfl (all2 W_c_34 W_c_35)

theorem W_c_37 : walk 188 [R, L, R, R, L, R, L, R, R, R, R, R, R] c_37 = true :=
  walk_node_of rec_c_37

theorem W_c_38 : walk 185 [R, L, R, R, L, R, L, R, R, R, R, R, L, R, R, R] c_38 = true :=
  walk_node_of rec_c_38

theorem W_c_39 : walk 183 [R, L, R, R, L, R, L, R, R, R, R, R, L, R, R, L, R, L] c_39 = true :=
  walk_node_of rec_c_39

theorem W_c_40 : walk 184 [R, L, R, R, L, R, L, R, R, R, R, R, L, R, R, L, R] c_40 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_39)

theorem W_c_41 : walk 185 [R, L, R, R, L, R, L, R, R, R, R, R, L, R, R, L] c_41 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_40)

theorem W_c_42 : walk 186 [R, L, R, R, L, R, L, R, R, R, R, R, L, R, R] c_42 = true :=
  walk_split_some (by decide +kernel) rec_c_42 (by decide +kernel) rfl (all2 W_c_38 W_c_41)

theorem W_c_43 : walk 186 [R, L, R, R, L, R, L, R, R, R, R, R, L, R, L] c_43 = true :=
  walk_node_of rec_c_43

theorem W_c_44 : walk 187 [R, L, R, R, L, R, L, R, R, R, R, R, L, R] c_44 = true :=
  walk_split_some (by decide +kernel) rec_c_44 (by decide +kernel) rfl (all2 W_c_42 W_c_43)

theorem W_c_45 : walk 188 [R, L, R, R, L, R, L, R, R, R, R, R, L] c_45 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_44)

theorem W_c_46 : walk 189 [R, L, R, R, L, R, L, R, R, R, R, R] c_46 = true :=
  walk_split_some (by decide +kernel) rec_c_46 (by decide +kernel) rfl (all2 W_c_37 W_c_45)

theorem W_c_47 : walk 189 [R, L, R, R, L, R, L, R, R, R, R, L] c_47 = true :=
  walk_node_of rec_c_47

theorem W_c_48 : walk 190 [R, L, R, R, L, R, L, R, R, R, R] c_48 = true :=
  walk_split_some (by decide +kernel) rec_c_48 (by decide +kernel) rfl (all2 W_c_46 W_c_47)

theorem W_c_49 : walk 188 [R, L, R, R, L, R, L, R, R, R, L, R, R] c_49 = true :=
  walk_node_of rec_c_49

theorem W_c_50 : walk 164 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_50 = true :=
  walk_node_of rec_c_50

theorem W_c_51 : walk 161 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, R] c_51 = true :=
  walk_node_of rec_c_51

theorem W_c_52 : walk 159 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L, R, L] c_52 = true :=
  walk_node_of rec_c_52

theorem W_c_53 : walk 160 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L, R] c_53 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_52)

theorem W_c_54 : walk 161 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L] c_54 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_53)

theorem W_c_55 : walk 162 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R] c_55 = true :=
  walk_split_some (by decide +kernel) rec_c_55 (by decide +kernel) rfl (all2 W_c_51 W_c_54)

theorem W_c_56 : walk 162 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L] c_56 = true :=
  walk_node_of rec_c_56

theorem W_c_57 : walk 163 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_57 = true :=
  walk_split_some (by decide +kernel) rec_c_57 (by decide +kernel) rfl (all2 W_c_55 W_c_56)

theorem W_c_58 : walk 164 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_58 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_57)

theorem W_c_59 : walk 165 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_59 = true :=
  walk_split_some (by decide +kernel) rec_c_59 (by decide +kernel) rfl (all2 W_c_50 W_c_58)

theorem W_c_60 : walk 165 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_60 = true :=
  walk_node_of rec_c_60

theorem W_c_61 : walk 166 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_61 = true :=
  walk_split_some (by decide +kernel) rec_c_61 (by decide +kernel) rfl (all2 W_c_59 W_c_60)

theorem W_c_62 : walk 164 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R] c_62 = true :=
  walk_node_of rec_c_62

theorem W_c_63 : walk 152 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R] c_63 = true :=
  walk_node_of rec_c_63

theorem W_c_64 : walk 149 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L, R, R, R] c_64 = true :=
  walk_node_of rec_c_64

theorem W_c_65 : walk 148 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L, R] c_65 = true :=
  walk_node_of rec_c_65

theorem W_c_66 : walk 149 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L] c_66 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_65)

theorem W_c_67 : walk 150 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L, R, R] c_67 = true :=
  walk_split_some (by decide +kernel) rec_c_67 (by decide +kernel) rfl (all2 W_c_64 W_c_66)

theorem W_c_68 : walk 150 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L, R, L] c_68 = true :=
  walk_node_of rec_c_68

theorem W_c_69 : walk 151 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L, R] c_69 = true :=
  walk_split_some (by decide +kernel) rec_c_69 (by decide +kernel) rfl (all2 W_c_67 W_c_68)

theorem W_c_70 : walk 152 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L] c_70 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_69)

theorem W_c_71 : walk 153 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R] c_71 = true :=
  walk_split_some (by decide +kernel) rec_c_71 (by decide +kernel) rfl (all2 W_c_63 W_c_70)

theorem W_c_72 : walk 153 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, L] c_72 = true :=
  walk_node_of rec_c_72

theorem W_c_73 : walk 154 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R] c_73 = true :=
  walk_split_some (by decide +kernel) rec_c_73 (by decide +kernel) rfl (all2 W_c_71 W_c_72)

theorem W_c_74 : walk 151 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, R, R] c_74 = true :=
  walk_node_of rec_c_74

theorem W_c_75 : walk 149 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, R, L, R, L] c_75 = true :=
  walk_node_of rec_c_75

theorem W_c_76 : walk 150 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, R, L, R] c_76 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_75)

theorem W_c_77 : walk 151 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, R, L] c_77 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_76)

theorem W_c_78 : walk 152 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, R] c_78 = true :=
  walk_split_some (by decide +kernel) rec_c_78 (by decide +kernel) rfl (all2 W_c_74 W_c_77)

theorem W_c_79 : walk 148 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R] c_79 = true :=
  walk_node_of rec_c_79

theorem W_c_80 : walk 145 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R, R, R] c_80 = true :=
  walk_node_of rec_c_80

theorem W_c_81 : walk 143 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R, R, L, R, L] c_81 = true :=
  walk_node_of rec_c_81

theorem W_c_82 : walk 144 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R, R, L, R] c_82 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_81)

theorem W_c_83 : walk 145 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R, R, L] c_83 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_82)

theorem W_c_84 : walk 146 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R, R] c_84 = true :=
  walk_split_some (by decide +kernel) rec_c_84 (by decide +kernel) rfl (all2 W_c_80 W_c_83)

theorem W_c_85 : walk 146 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R, L] c_85 = true :=
  walk_node_of rec_c_85

theorem W_c_86 : walk 147 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L, R] c_86 = true :=
  walk_split_some (by decide +kernel) rec_c_86 (by decide +kernel) rfl (all2 W_c_84 W_c_85)

theorem W_c_87 : walk 148 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L] c_87 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_86)

theorem W_c_88 : walk 149 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R] c_88 = true :=
  walk_split_some (by decide +kernel) rec_c_88 (by decide +kernel) rfl (all2 W_c_79 W_c_87)

theorem W_c_89 : walk 149 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R, L] c_89 = true :=
  walk_node_of rec_c_89

theorem W_c_90 : walk 150 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, R] c_90 = true :=
  walk_split_some (by decide +kernel) rec_c_90 (by decide +kernel) rfl (all2 W_c_88 W_c_89)

theorem W_c_91 : walk 148 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, R] c_91 = true :=
  walk_node_of rec_c_91

theorem W_c_92 : walk 128 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_92 = true :=
  walk_node_of rec_c_92

theorem W_c_93 : walk 125 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, R] c_93 = true :=
  walk_node_of rec_c_93

theorem W_c_94 : walk 123 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L, R, L] c_94 = true :=
  walk_node_of rec_c_94

theorem W_c_95 : walk 124 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L, R] c_95 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_94)

theorem W_c_96 : walk 125 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R, L] c_96 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_95)

theorem W_c_97 : walk 126 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R] c_97 = true :=
  walk_split_some (by decide +kernel) rec_c_97 (by decide +kernel) rfl (all2 W_c_93 W_c_96)

theorem W_c_98 : walk 126 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L] c_98 = true :=
  walk_node_of rec_c_98

theorem W_c_99 : walk 127 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_99 = true :=
  walk_split_some (by decide +kernel) rec_c_99 (by decide +kernel) rfl (all2 W_c_97 W_c_98)

theorem W_c_100 : walk 128 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_100 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_99)

theorem W_c_101 : walk 129 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_101 = true :=
  walk_split_some (by decide +kernel) rec_c_101 (by decide +kernel) rfl (all2 W_c_92 W_c_100)

theorem W_c_102 : walk 129 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_102 = true :=
  walk_node_of rec_c_102

theorem W_c_103 : walk 130 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_103 = true :=
  walk_split_some (by decide +kernel) rec_c_103 (by decide +kernel) rfl (all2 W_c_101 W_c_102)

theorem W_c_104 : walk 128 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, R] c_104 = true :=
  walk_node_of rec_c_104

theorem W_c_105 : walk 110 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_105 = true :=
  walk_node_of rec_c_105

theorem W_c_106 : walk 110 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_106 = true :=
  walk_node_of rec_c_106

theorem W_c_107 : walk 111 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_107 = true :=
  walk_split_some (by decide +kernel) rec_c_107 (by decide +kernel) rfl (all2 W_c_105 W_c_106)

theorem W_c_108 : walk 111 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_108 = true :=
  walk_node_of rec_c_108

theorem W_c_109 : walk 112 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_109 = true :=
  walk_split_some (by decide +kernel) rec_c_109 (by decide +kernel) rfl (all2 W_c_107 W_c_108)

theorem W_c_110 : walk 112 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_110 = true :=
  walk_node_of rec_c_110

theorem W_c_111 : walk 113 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_111 = true :=
  walk_split_some (by decide +kernel) rec_c_111 (by decide +kernel) rfl (all2 W_c_109 W_c_110)

theorem W_c_112 : walk 113 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_112 = true :=
  walk_node_of rec_c_112

theorem W_c_113 : walk 114 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_113 = true :=
  walk_split_some (by decide +kernel) rec_c_113 (by decide +kernel) rfl (all2 W_c_111 W_c_112)

theorem W_c_114 : walk 114 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_114 = true :=
  walk_node_of rec_c_114

theorem W_c_115 : walk 115 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R] c_115 = true :=
  walk_split_some (by decide +kernel) rec_c_115 (by decide +kernel) rfl (all2 W_c_113 W_c_114)

theorem W_c_116 : walk 115 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, L] c_116 = true :=
  walk_node_of rec_c_116

theorem W_c_117 : walk 116 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R] c_117 = true :=
  walk_split_some (by decide +kernel) rec_c_117 (by decide +kernel) rfl (all2 W_c_115 W_c_116)

theorem W_c_118 : walk 116 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L] c_118 = true :=
  walk_node_of rec_c_118

theorem W_c_119 : walk 117 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R] c_119 = true :=
  walk_split_some (by decide +kernel) rec_c_119 (by decide +kernel) rfl (all2 W_c_117 W_c_118)

theorem W_c_120 : walk 117 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, L] c_120 = true :=
  walk_node_of rec_c_120

theorem W_c_121 : walk 118 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R] c_121 = true :=
  walk_split_some (by decide +kernel) rec_c_121 (by decide +kernel) rfl (all2 W_c_119 W_c_120)

theorem W_c_122 : walk 118 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L] c_122 = true :=
  walk_node_of rec_c_122

theorem W_c_123 : walk 119 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R] c_123 = true :=
  walk_split_some (by decide +kernel) rec_c_123 (by decide +kernel) rfl (all2 W_c_121 W_c_122)

theorem W_c_124 : walk 119 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, L] c_124 = true :=
  walk_node_of rec_c_124

theorem W_c_125 : walk 120 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R] c_125 = true :=
  walk_split_some (by decide +kernel) rec_c_125 (by decide +kernel) rfl (all2 W_c_123 W_c_124)

theorem W_c_126 : walk 120 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, L] c_126 = true :=
  walk_node_of rec_c_126

theorem W_c_127 : walk 121 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R] c_127 = true :=
  walk_split_some (by decide +kernel) rec_c_127 (by decide +kernel) rfl (all2 W_c_125 W_c_126)

theorem W_c_128 : walk 121 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, L] c_128 = true :=
  walk_node_of rec_c_128

theorem W_c_129 : walk 122 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R] c_129 = true :=
  walk_split_some (by decide +kernel) rec_c_129 (by decide +kernel) rfl (all2 W_c_127 W_c_128)

theorem W_c_130 : walk 122 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, L] c_130 = true :=
  walk_node_of rec_c_130

theorem W_c_131 : walk 123 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R] c_131 = true :=
  walk_split_some (by decide +kernel) rec_c_131 (by decide +kernel) rfl (all2 W_c_129 W_c_130)

theorem W_c_132 : walk 123 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, L] c_132 = true :=
  walk_node_of rec_c_132

theorem W_c_133 : walk 124 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R] c_133 = true :=
  walk_split_some (by decide +kernel) rec_c_133 (by decide +kernel) rfl (all2 W_c_131 W_c_132)

theorem W_c_134 : walk 124 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L] c_134 = true :=
  walk_node_of rec_c_134

theorem W_c_135 : walk 125 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R] c_135 = true :=
  walk_split_some (by decide +kernel) rec_c_135 (by decide +kernel) rfl (all2 W_c_133 W_c_134)

theorem W_c_136 : walk 125 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, L] c_136 = true :=
  walk_node_of rec_c_136

theorem W_c_137 : walk 126 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R] c_137 = true :=
  walk_split_some (by decide +kernel) rec_c_137 (by decide +kernel) rfl (all2 W_c_135 W_c_136)

theorem W_c_138 : walk 126 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, L] c_138 = true :=
  walk_node_of rec_c_138

theorem W_c_139 : walk 127 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R] c_139 = true :=
  walk_split_some (by decide +kernel) rec_c_139 (by decide +kernel) rfl (all2 W_c_137 W_c_138)

theorem W_c_140 : walk 128 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L] c_140 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_139)

theorem W_c_141 : walk 129 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_141 = true :=
  walk_split_some (by decide +kernel) rec_c_141 (by decide +kernel) rfl (all2 W_c_104 W_c_140)

theorem W_c_142 : walk 130 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_142 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_141)

theorem W_c_143 : walk 131 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_143 = true :=
  walk_split_some (by decide +kernel) rec_c_143 (by decide +kernel) rfl (all2 W_c_103 W_c_142)

theorem W_c_144 : walk 131 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_144 = true :=
  walk_node_of rec_c_144

theorem W_c_145 : walk 132 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_145 = true :=
  walk_split_some (by decide +kernel) rec_c_145 (by decide +kernel) rfl (all2 W_c_143 W_c_144)

theorem W_c_146 : walk 131 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_146 = true :=
  walk_node_of rec_c_146

theorem W_c_147 : walk 132 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_147 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_146)

theorem W_c_148 : walk 133 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_148 = true :=
  walk_split_some (by decide +kernel) rec_c_148 (by decide +kernel) rfl (all2 W_c_145 W_c_147)

theorem W_c_149 : walk 133 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_149 = true :=
  walk_node_of rec_c_149

theorem W_c_150 : walk 134 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_150 = true :=
  walk_split_some (by decide +kernel) rec_c_150 (by decide +kernel) rfl (all2 W_c_148 W_c_149)

theorem W_c_151 : walk 134 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_151 = true :=
  walk_node_of rec_c_151

theorem W_c_152 : walk 135 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R] c_152 = true :=
  walk_split_some (by decide +kernel) rec_c_152 (by decide +kernel) rfl (all2 W_c_150 W_c_151)

theorem W_c_153 : walk 135 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, L] c_153 = true :=
  walk_node_of rec_c_153

theorem W_c_154 : walk 136 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R] c_154 = true :=
  walk_split_some (by decide +kernel) rec_c_154 (by decide +kernel) rfl (all2 W_c_152 W_c_153)

theorem W_c_155 : walk 136 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L] c_155 = true :=
  walk_node_of rec_c_155

theorem W_c_156 : walk 137 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R] c_156 = true :=
  walk_split_some (by decide +kernel) rec_c_156 (by decide +kernel) rfl (all2 W_c_154 W_c_155)

theorem W_c_157 : walk 137 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R, L] c_157 = true :=
  walk_node_of rec_c_157

theorem W_c_158 : walk 138 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, R] c_158 = true :=
  walk_split_some (by decide +kernel) rec_c_158 (by decide +kernel) rfl (all2 W_c_156 W_c_157)

theorem W_c_159 : walk 138 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R, L] c_159 = true :=
  walk_node_of rec_c_159

theorem W_c_160 : walk 139 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, R] c_160 = true :=
  walk_split_some (by decide +kernel) rec_c_160 (by decide +kernel) rfl (all2 W_c_158 W_c_159)

theorem W_c_161 : walk 139 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R, L] c_161 = true :=
  walk_node_of rec_c_161

theorem W_c_162 : walk 140 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, R] c_162 = true :=
  walk_split_some (by decide +kernel) rec_c_162 (by decide +kernel) rfl (all2 W_c_160 W_c_161)

theorem W_c_163 : walk 140 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R, L] c_163 = true :=
  walk_node_of rec_c_163

theorem W_c_164 : walk 141 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, R] c_164 = true :=
  walk_split_some (by decide +kernel) rec_c_164 (by decide +kernel) rfl (all2 W_c_162 W_c_163)

theorem W_c_165 : walk 141 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R, L] c_165 = true :=
  walk_node_of rec_c_165

theorem W_c_166 : walk 142 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, R] c_166 = true :=
  walk_split_some (by decide +kernel) rec_c_166 (by decide +kernel) rfl (all2 W_c_164 W_c_165)

theorem W_c_167 : walk 142 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R, L] c_167 = true :=
  walk_node_of rec_c_167

theorem W_c_168 : walk 143 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, R] c_168 = true :=
  walk_split_some (by decide +kernel) rec_c_168 (by decide +kernel) rfl (all2 W_c_166 W_c_167)

theorem W_c_169 : walk 143 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R, L] c_169 = true :=
  walk_node_of rec_c_169

theorem W_c_170 : walk 144 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, R] c_170 = true :=
  walk_split_some (by decide +kernel) rec_c_170 (by decide +kernel) rfl (all2 W_c_168 W_c_169)

theorem W_c_171 : walk 144 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R, L] c_171 = true :=
  walk_node_of rec_c_171

theorem W_c_172 : walk 145 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, R] c_172 = true :=
  walk_split_some (by decide +kernel) rec_c_172 (by decide +kernel) rfl (all2 W_c_170 W_c_171)

theorem W_c_173 : walk 145 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R, L] c_173 = true :=
  walk_node_of rec_c_173

theorem W_c_174 : walk 146 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, R] c_174 = true :=
  walk_split_some (by decide +kernel) rec_c_174 (by decide +kernel) rfl (all2 W_c_172 W_c_173)

theorem W_c_175 : walk 146 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R, L] c_175 = true :=
  walk_node_of rec_c_175

theorem W_c_176 : walk 147 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L, R] c_176 = true :=
  walk_split_some (by decide +kernel) rec_c_176 (by decide +kernel) rfl (all2 W_c_174 W_c_175)

theorem W_c_177 : walk 148 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R, L] c_177 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_176)

theorem W_c_178 : walk 149 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L, R] c_178 = true :=
  walk_split_some (by decide +kernel) rec_c_178 (by decide +kernel) rfl (all2 W_c_91 W_c_177)

theorem W_c_179 : walk 150 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R, L] c_179 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_178)

theorem W_c_180 : walk 151 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L, R] c_180 = true :=
  walk_split_some (by decide +kernel) rec_c_180 (by decide +kernel) rfl (all2 W_c_90 W_c_179)

theorem W_c_181 : walk 152 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R, L] c_181 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_180)

theorem W_c_182 : walk 153 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L, R] c_182 = true :=
  walk_split_some (by decide +kernel) rec_c_182 (by decide +kernel) rfl (all2 W_c_78 W_c_181)

theorem W_c_183 : walk 154 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L] c_183 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_182)

theorem W_c_184 : walk 155 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R] c_184 = true :=
  walk_split_some (by decide +kernel) rec_c_184 (by decide +kernel) rfl (all2 W_c_73 W_c_183)

theorem W_c_185 : walk 155 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R, L] c_185 = true :=
  walk_node_of rec_c_185

theorem W_c_186 : walk 156 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, R] c_186 = true :=
  walk_split_some (by decide +kernel) rec_c_186 (by decide +kernel) rfl (all2 W_c_184 W_c_185)

theorem W_c_187 : walk 155 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, L, R] c_187 = true :=
  walk_node_of rec_c_187

theorem W_c_188 : walk 156 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R, L] c_188 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_187)

theorem W_c_189 : walk 157 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, R] c_189 = true :=
  walk_split_some (by decide +kernel) rec_c_189 (by decide +kernel) rfl (all2 W_c_186 W_c_188)

theorem W_c_190 : walk 156 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, L, R] c_190 = true :=
  walk_node_of rec_c_190

theorem W_c_191 : walk 157 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R, L] c_191 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_190)

theorem W_c_192 : walk 158 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, R] c_192 = true :=
  walk_split_some (by decide +kernel) rec_c_192 (by decide +kernel) rfl (all2 W_c_189 W_c_191)

theorem W_c_193 : walk 157 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, L, R] c_193 = true :=
  walk_node_of rec_c_193

theorem W_c_194 : walk 158 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R, L] c_194 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_193)

theorem W_c_195 : walk 159 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, R] c_195 = true :=
  walk_split_some (by decide +kernel) rec_c_195 (by decide +kernel) rfl (all2 W_c_192 W_c_194)

theorem W_c_196 : walk 159 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R, L] c_196 = true :=
  walk_node_of rec_c_196

theorem W_c_197 : walk 160 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, R] c_197 = true :=
  walk_split_some (by decide +kernel) rec_c_197 (by decide +kernel) rfl (all2 W_c_195 W_c_196)

theorem W_c_198 : walk 160 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R, L] c_198 = true :=
  walk_node_of rec_c_198

theorem W_c_199 : walk 161 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, R] c_199 = true :=
  walk_split_some (by decide +kernel) rec_c_199 (by decide +kernel) rfl (all2 W_c_197 W_c_198)

theorem W_c_200 : walk 161 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R, L] c_200 = true :=
  walk_node_of rec_c_200

theorem W_c_201 : walk 162 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, R] c_201 = true :=
  walk_split_some (by decide +kernel) rec_c_201 (by decide +kernel) rfl (all2 W_c_199 W_c_200)

theorem W_c_202 : walk 162 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R, L] c_202 = true :=
  walk_node_of rec_c_202

theorem W_c_203 : walk 163 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L, R] c_203 = true :=
  walk_split_some (by decide +kernel) rec_c_203 (by decide +kernel) rfl (all2 W_c_201 W_c_202)

theorem W_c_204 : walk 164 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R, L] c_204 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_203)

theorem W_c_205 : walk 165 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_205 = true :=
  walk_split_some (by decide +kernel) rec_c_205 (by decide +kernel) rfl (all2 W_c_62 W_c_204)

theorem W_c_206 : walk 166 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_206 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_205)

theorem W_c_207 : walk 167 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_207 = true :=
  walk_split_some (by decide +kernel) rec_c_207 (by decide +kernel) rfl (all2 W_c_61 W_c_206)

theorem W_c_208 : walk 167 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_208 = true :=
  walk_node_of rec_c_208

theorem W_c_209 : walk 168 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_209 = true :=
  walk_split_some (by decide +kernel) rec_c_209 (by decide +kernel) rfl (all2 W_c_207 W_c_208)

theorem W_c_210 : walk 167 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_210 = true :=
  walk_node_of rec_c_210

theorem W_c_211 : walk 168 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_211 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_210)

theorem W_c_212 : walk 169 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_212 = true :=
  walk_split_some (by decide +kernel) rec_c_212 (by decide +kernel) rfl (all2 W_c_209 W_c_211)

theorem W_c_213 : walk 168 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L, R] c_213 = true :=
  walk_node_of rec_c_213

theorem W_c_214 : walk 169 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_214 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_213)

theorem W_c_215 : walk 170 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_215 = true :=
  walk_split_some (by decide +kernel) rec_c_215 (by decide +kernel) rfl (all2 W_c_212 W_c_214)

theorem W_c_216 : walk 170 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_216 = true :=
  walk_node_of rec_c_216

theorem W_c_217 : walk 171 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_217 = true :=
  walk_split_some (by decide +kernel) rec_c_217 (by decide +kernel) rfl (all2 W_c_215 W_c_216)

theorem W_c_218 : walk 171 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_218 = true :=
  walk_node_of rec_c_218

theorem W_c_219 : walk 172 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_219 = true :=
  walk_split_some (by decide +kernel) rec_c_219 (by decide +kernel) rfl (all2 W_c_217 W_c_218)

theorem W_c_220 : walk 172 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_220 = true :=
  walk_node_of rec_c_220

theorem W_c_221 : walk 173 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_221 = true :=
  walk_split_some (by decide +kernel) rec_c_221 (by decide +kernel) rfl (all2 W_c_219 W_c_220)

theorem W_c_222 : walk 173 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_222 = true :=
  walk_node_of rec_c_222

theorem W_c_223 : walk 174 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, R] c_223 = true :=
  walk_split_some (by decide +kernel) rec_c_223 (by decide +kernel) rfl (all2 W_c_221 W_c_222)

theorem W_c_224 : walk 174 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R, L] c_224 = true :=
  walk_node_of rec_c_224

theorem W_c_225 : walk 175 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, R] c_225 = true :=
  walk_split_some (by decide +kernel) rec_c_225 (by decide +kernel) rfl (all2 W_c_223 W_c_224)

theorem W_c_226 : walk 175 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R, L] c_226 = true :=
  walk_node_of rec_c_226

theorem W_c_227 : walk 176 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, R] c_227 = true :=
  walk_split_some (by decide +kernel) rec_c_227 (by decide +kernel) rfl (all2 W_c_225 W_c_226)

theorem W_c_228 : walk 176 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R, L] c_228 = true :=
  walk_node_of rec_c_228

theorem W_c_229 : walk 177 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, R] c_229 = true :=
  walk_split_some (by decide +kernel) rec_c_229 (by decide +kernel) rfl (all2 W_c_227 W_c_228)

theorem W_c_230 : walk 177 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R, L] c_230 = true :=
  walk_node_of rec_c_230

theorem W_c_231 : walk 178 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, R] c_231 = true :=
  walk_split_some (by decide +kernel) rec_c_231 (by decide +kernel) rfl (all2 W_c_229 W_c_230)

theorem W_c_232 : walk 178 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R, L] c_232 = true :=
  walk_node_of rec_c_232

theorem W_c_233 : walk 179 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, R] c_233 = true :=
  walk_split_some (by decide +kernel) rec_c_233 (by decide +kernel) rfl (all2 W_c_231 W_c_232)

theorem W_c_234 : walk 179 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R, L] c_234 = true :=
  walk_node_of rec_c_234

theorem W_c_235 : walk 180 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, R] c_235 = true :=
  walk_split_some (by decide +kernel) rec_c_235 (by decide +kernel) rfl (all2 W_c_233 W_c_234)

theorem W_c_236 : walk 180 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R, L] c_236 = true :=
  walk_node_of rec_c_236

theorem W_c_237 : walk 181 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, R] c_237 = true :=
  walk_split_some (by decide +kernel) rec_c_237 (by decide +kernel) rfl (all2 W_c_235 W_c_236)

theorem W_c_238 : walk 181 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R, L] c_238 = true :=
  walk_node_of rec_c_238

theorem W_c_239 : walk 182 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, R] c_239 = true :=
  walk_split_some (by decide +kernel) rec_c_239 (by decide +kernel) rfl (all2 W_c_237 W_c_238)

theorem W_c_240 : walk 182 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R, L] c_240 = true :=
  walk_node_of rec_c_240

theorem W_c_241 : walk 183 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, R] c_241 = true :=
  walk_split_some (by decide +kernel) rec_c_241 (by decide +kernel) rfl (all2 W_c_239 W_c_240)

theorem W_c_242 : walk 183 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R, L] c_242 = true :=
  walk_node_of rec_c_242

theorem W_c_243 : walk 184 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, R] c_243 = true :=
  walk_split_some (by decide +kernel) rec_c_243 (by decide +kernel) rfl (all2 W_c_241 W_c_242)

theorem W_c_244 : walk 184 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R, L] c_244 = true :=
  walk_node_of rec_c_244

theorem W_c_245 : walk 185 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, R] c_245 = true :=
  walk_split_some (by decide +kernel) rec_c_245 (by decide +kernel) rfl (all2 W_c_243 W_c_244)

theorem W_c_246 : walk 185 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R, L] c_246 = true :=
  walk_node_of rec_c_246

theorem W_c_247 : walk 186 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, R] c_247 = true :=
  walk_split_some (by decide +kernel) rec_c_247 (by decide +kernel) rfl (all2 W_c_245 W_c_246)

theorem W_c_248 : walk 186 [R, L, R, R, L, R, L, R, R, R, L, R, L, R, L] c_248 = true :=
  walk_node_of rec_c_248

theorem W_c_249 : walk 187 [R, L, R, R, L, R, L, R, R, R, L, R, L, R] c_249 = true :=
  walk_split_some (by decide +kernel) rec_c_249 (by decide +kernel) rfl (all2 W_c_247 W_c_248)

theorem W_c_250 : walk 188 [R, L, R, R, L, R, L, R, R, R, L, R, L] c_250 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_249)

theorem W_c_251 : walk 189 [R, L, R, R, L, R, L, R, R, R, L, R] c_251 = true :=
  walk_split_some (by decide +kernel) rec_c_251 (by decide +kernel) rfl (all2 W_c_49 W_c_250)

theorem W_c_252 : walk 190 [R, L, R, R, L, R, L, R, R, R, L] c_252 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_251)

theorem W_c_253 : walk 191 [R, L, R, R, L, R, L, R, R, R] c_253 = true :=
  walk_split_some (by decide +kernel) rec_c_253 (by decide +kernel) rfl (all2 W_c_48 W_c_252)

theorem W_c_254 : walk 191 [R, L, R, R, L, R, L, R, R, L] c_254 = true :=
  walk_node_of rec_c_254

theorem W_c_255 : walk 192 [R, L, R, R, L, R, L, R, R] c_255 = true :=
  walk_split_some (by decide +kernel) rec_c_255 (by decide +kernel) rfl (all2 W_c_253 W_c_254)

theorem W_c_256 : walk 190 [R, L, R, R, L, R, L, R, L, R, R] c_256 = true :=
  walk_node_of rec_c_256

theorem W_c_257 : walk 189 [R, L, R, R, L, R, L, R, L, R, L, R] c_257 = true :=
  walk_node_of rec_c_257

theorem W_c_258 : walk 190 [R, L, R, R, L, R, L, R, L, R, L] c_258 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_257)

theorem W_c_259 : walk 191 [R, L, R, R, L, R, L, R, L, R] c_259 = true :=
  walk_split_some (by decide +kernel) rec_c_259 (by decide +kernel) rfl (all2 W_c_256 W_c_258)

theorem W_c_260 : walk 192 [R, L, R, R, L, R, L, R, L] c_260 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_259)

theorem W_c_261 : walk 193 [R, L, R, R, L, R, L, R] c_261 = true :=
  walk_split_some (by decide +kernel) rec_c_261 (by decide +kernel) rfl (all2 W_c_255 W_c_260)

theorem W_c_262 : walk 194 [R, L, R, R, L, R, L] c_262 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_261)

theorem W_c_263 : walk 195 [R, L, R, R, L, R] c_263 = true :=
  walk_split_some (by decide +kernel) rec_c_263 (by decide +kernel) rfl (all2 W_c_36 W_c_262)

theorem W_c_264 : walk 196 [R, L, R, R, L] c_264 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_263)

theorem W_c_265 : walk 197 [R, L, R, R] c_265 = true :=
  walk_split_some (by decide +kernel) rec_c_265 (by decide +kernel) rfl (all2 W_c_11 W_c_264)

theorem W_c_266 : walk 197 [R, L, R, L] c_266 = true :=
  walk_node_of rec_c_266

theorem W_c_267 : walk 198 [R, L, R] c_267 = true :=
  walk_split_some (by decide +kernel) rec_c_267 (by decide +kernel) rfl (all2 W_c_265 W_c_266)

theorem W_c_268 : walk 194 [R, L, L, R, R, R, R] c_268 = true :=
  walk_node_of rec_c_268

theorem W_c_269 : walk 193 [R, L, L, R, R, R, L, R] c_269 = true :=
  walk_node_of rec_c_269

theorem W_c_270 : walk 192 [R, L, L, R, R, R, L, L, R] c_270 = true :=
  walk_node_of rec_c_270

theorem W_c_271 : walk 193 [R, L, L, R, R, R, L, L] c_271 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_270)

theorem W_c_272 : walk 194 [R, L, L, R, R, R, L] c_272 = true :=
  walk_split_some (by decide +kernel) rec_c_272 (by decide +kernel) rfl (all2 W_c_269 W_c_271)

theorem W_c_273 : walk 195 [R, L, L, R, R, R] c_273 = true :=
  walk_split_some (by decide +kernel) rec_c_273 (by decide +kernel) rfl (all2 W_c_268 W_c_272)

theorem W_c_274 : walk 195 [R, L, L, R, R, L] c_274 = true :=
  walk_node_of rec_c_274

theorem W_c_275 : walk 196 [R, L, L, R, R] c_275 = true :=
  walk_split_some (by decide +kernel) rec_c_275 (by decide +kernel) rfl (all2 W_c_273 W_c_274)

theorem W_c_276 : walk 191 [R, L, L, R, L, R, R, R, R, R] c_276 = true :=
  walk_node_of rec_c_276

theorem W_c_277 : walk 190 [R, L, L, R, L, R, R, R, R, L, R] c_277 = true :=
  walk_node_of rec_c_277

theorem W_c_278 : walk 189 [R, L, L, R, L, R, R, R, R, L, L, R] c_278 = true :=
  walk_node_of rec_c_278

theorem W_c_279 : walk 190 [R, L, L, R, L, R, R, R, R, L, L] c_279 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_278)

theorem W_c_280 : walk 191 [R, L, L, R, L, R, R, R, R, L] c_280 = true :=
  walk_split_some (by decide +kernel) rec_c_280 (by decide +kernel) rfl (all2 W_c_277 W_c_279)

theorem W_c_281 : walk 192 [R, L, L, R, L, R, R, R, R] c_281 = true :=
  walk_split_some (by decide +kernel) rec_c_281 (by decide +kernel) rfl (all2 W_c_276 W_c_280)

theorem W_c_282 : walk 192 [R, L, L, R, L, R, R, R, L] c_282 = true :=
  walk_node_of rec_c_282

theorem W_c_283 : walk 193 [R, L, L, R, L, R, R, R] c_283 = true :=
  walk_split_some (by decide +kernel) rec_c_283 (by decide +kernel) rfl (all2 W_c_281 W_c_282)

theorem W_c_284 : walk 188 [R, L, L, R, L, R, R, L, R, R, R, R, R] c_284 = true :=
  walk_node_of rec_c_284

theorem W_c_285 : walk 187 [R, L, L, R, L, R, R, L, R, R, R, R, L, R] c_285 = true :=
  walk_node_of rec_c_285

theorem W_c_286 : walk 186 [R, L, L, R, L, R, R, L, R, R, R, R, L, L, R] c_286 = true :=
  walk_node_of rec_c_286

theorem W_c_287 : walk 187 [R, L, L, R, L, R, R, L, R, R, R, R, L, L] c_287 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_286)

theorem W_c_288 : walk 188 [R, L, L, R, L, R, R, L, R, R, R, R, L] c_288 = true :=
  walk_split_some (by decide +kernel) rec_c_288 (by decide +kernel) rfl (all2 W_c_285 W_c_287)

theorem W_c_289 : walk 189 [R, L, L, R, L, R, R, L, R, R, R, R] c_289 = true :=
  walk_split_some (by decide +kernel) rec_c_289 (by decide +kernel) rfl (all2 W_c_284 W_c_288)

theorem W_c_290 : walk 189 [R, L, L, R, L, R, R, L, R, R, R, L] c_290 = true :=
  walk_node_of rec_c_290

theorem W_c_291 : walk 190 [R, L, L, R, L, R, R, L, R, R, R] c_291 = true :=
  walk_split_some (by decide +kernel) rec_c_291 (by decide +kernel) rfl (all2 W_c_289 W_c_290)

theorem W_c_292 : walk 185 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, R, R] c_292 = true :=
  walk_node_of rec_c_292

theorem W_c_293 : walk 184 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, R, L, R] c_293 = true :=
  walk_node_of rec_c_293

theorem W_c_294 : walk 183 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, R, L, L, R] c_294 = true :=
  walk_node_of rec_c_294

theorem W_c_295 : walk 184 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, R, L, L] c_295 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_294)

theorem W_c_296 : walk 185 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, R, L] c_296 = true :=
  walk_split_some (by decide +kernel) rec_c_296 (by decide +kernel) rfl (all2 W_c_293 W_c_295)

theorem W_c_297 : walk 186 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, R] c_297 = true :=
  walk_split_some (by decide +kernel) rec_c_297 (by decide +kernel) rfl (all2 W_c_292 W_c_296)

theorem W_c_298 : walk 186 [R, L, L, R, L, R, R, L, R, R, L, R, R, R, L] c_298 = true :=
  walk_node_of rec_c_298

theorem W_c_299 : walk 187 [R, L, L, R, L, R, R, L, R, R, L, R, R, R] c_299 = true :=
  walk_split_some (by decide +kernel) rec_c_299 (by decide +kernel) rfl (all2 W_c_297 W_c_298)

theorem W_c_300 : walk 184 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, R] c_300 = true :=
  walk_node_of rec_c_300

theorem W_c_301 : walk 181 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, R, R] c_301 = true :=
  walk_node_of rec_c_301

theorem W_c_302 : walk 180 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R] c_302 = true :=
  walk_node_of rec_c_302

theorem W_c_303 : walk 179 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, R, L, L, R] c_303 = true :=
  walk_node_of rec_c_303

theorem W_c_304 : walk 180 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, R, L, L] c_304 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_303)

theorem W_c_305 : walk 181 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, R, L] c_305 = true :=
  walk_split_some (by decide +kernel) rec_c_305 (by decide +kernel) rfl (all2 W_c_302 W_c_304)

theorem W_c_306 : walk 182 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, R] c_306 = true :=
  walk_split_some (by decide +kernel) rec_c_306 (by decide +kernel) rfl (all2 W_c_301 W_c_305)

theorem W_c_307 : walk 182 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R, L] c_307 = true :=
  walk_node_of rec_c_307

theorem W_c_308 : walk 183 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, R] c_308 = true :=
  walk_split_some (by decide +kernel) rec_c_308 (by decide +kernel) rfl (all2 W_c_306 W_c_307)

theorem W_c_309 : walk 181 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, L, R, L] c_309 = true :=
  walk_node_of rec_c_309

theorem W_c_310 : walk 182 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, L, R] c_310 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_309)

theorem W_c_311 : walk 183 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L, L] c_311 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_310)

theorem W_c_312 : walk 184 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R, L] c_312 = true :=
  walk_split_some (by decide +kernel) rec_c_312 (by decide +kernel) rfl (all2 W_c_308 W_c_311)

theorem W_c_313 : walk 185 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, R] c_313 = true :=
  walk_split_some (by decide +kernel) rec_c_313 (by decide +kernel) rfl (all2 W_c_300 W_c_312)

theorem W_c_314 : walk 185 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R, L] c_314 = true :=
  walk_node_of rec_c_314

theorem W_c_315 : walk 186 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, R] c_315 = true :=
  walk_split_some (by decide +kernel) rec_c_315 (by decide +kernel) rfl (all2 W_c_313 W_c_314)

theorem W_c_316 : walk 182 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, L, R, L, R, R] c_316 = true :=
  walk_node_of rec_c_316

theorem W_c_317 : walk 183 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, L, R, L, R] c_317 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_316)

theorem W_c_318 : walk 183 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, L, R, L, L] c_318 = true :=
  walk_node_of rec_c_318

theorem W_c_319 : walk 184 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, L, R, L] c_319 = true :=
  walk_split_some (by decide +kernel) rec_c_319 (by decide +kernel) rfl (all2 W_c_317 W_c_318)

theorem W_c_320 : walk 185 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, L, R] c_320 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_319)

theorem W_c_321 : walk 186 [R, L, L, R, L, R, R, L, R, R, L, R, R, L, L] c_321 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_320)

theorem W_c_322 : walk 187 [R, L, L, R, L, R, R, L, R, R, L, R, R, L] c_322 = true :=
  walk_split_some (by decide +kernel) rec_c_322 (by decide +kernel) rfl (all2 W_c_315 W_c_321)

theorem W_c_323 : walk 188 [R, L, L, R, L, R, R, L, R, R, L, R, R] c_323 = true :=
  walk_split_some (by decide +kernel) rec_c_323 (by decide +kernel) rfl (all2 W_c_299 W_c_322)

theorem W_c_324 : walk 188 [R, L, L, R, L, R, R, L, R, R, L, R, L] c_324 = true :=
  walk_node_of rec_c_324

theorem W_c_325 : walk 189 [R, L, L, R, L, R, R, L, R, R, L, R] c_325 = true :=
  walk_split_some (by decide +kernel) rec_c_325 (by decide +kernel) rfl (all2 W_c_323 W_c_324)

theorem W_c_326 : walk 185 [R, L, L, R, L, R, R, L, R, R, L, L, R, L, R, R] c_326 = true :=
  walk_node_of rec_c_326

theorem W_c_327 : walk 186 [R, L, L, R, L, R, R, L, R, R, L, L, R, L, R] c_327 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_326)

theorem W_c_328 : walk 186 [R, L, L, R, L, R, R, L, R, R, L, L, R, L, L] c_328 = true :=
  walk_node_of rec_c_328

theorem W_c_329 : walk 187 [R, L, L, R, L, R, R, L, R, R, L, L, R, L] c_329 = true :=
  walk_split_some (by decide +kernel) rec_c_329 (by decide +kernel) rfl (all2 W_c_327 W_c_328)

theorem W_c_330 : walk 188 [R, L, L, R, L, R, R, L, R, R, L, L, R] c_330 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_329)

theorem W_c_331 : walk 189 [R, L, L, R, L, R, R, L, R, R, L, L] c_331 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_330)

theorem W_c_332 : walk 190 [R, L, L, R, L, R, R, L, R, R, L] c_332 = true :=
  walk_split_some (by decide +kernel) rec_c_332 (by decide +kernel) rfl (all2 W_c_325 W_c_331)

theorem W_c_333 : walk 191 [R, L, L, R, L, R, R, L, R, R] c_333 = true :=
  walk_split_some (by decide +kernel) rec_c_333 (by decide +kernel) rfl (all2 W_c_291 W_c_332)

theorem W_c_334 : walk 189 [R, L, L, R, L, R, R, L, R, L, R, R] c_334 = true :=
  walk_node_of rec_c_334

theorem W_c_335 : walk 188 [R, L, L, R, L, R, R, L, R, L, R, L, R] c_335 = true :=
  walk_node_of rec_c_335

theorem W_c_336 : walk 187 [R, L, L, R, L, R, R, L, R, L, R, L, L, R] c_336 = true :=
  walk_node_of rec_c_336

theorem W_c_337 : walk 188 [R, L, L, R, L, R, R, L, R, L, R, L, L] c_337 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_336)

theorem W_c_338 : walk 189 [R, L, L, R, L, R, R, L, R, L, R, L] c_338 = true :=
  walk_split_some (by decide +kernel) rec_c_338 (by decide +kernel) rfl (all2 W_c_335 W_c_337)

theorem W_c_339 : walk 190 [R, L, L, R, L, R, R, L, R, L, R] c_339 = true :=
  walk_split_some (by decide +kernel) rec_c_339 (by decide +kernel) rfl (all2 W_c_334 W_c_338)

theorem W_c_340 : walk 190 [R, L, L, R, L, R, R, L, R, L, L] c_340 = true :=
  walk_node_of rec_c_340

theorem W_c_341 : walk 191 [R, L, L, R, L, R, R, L, R, L] c_341 = true :=
  walk_split_some (by decide +kernel) rec_c_341 (by decide +kernel) rfl (all2 W_c_339 W_c_340)

theorem W_c_342 : walk 192 [R, L, L, R, L, R, R, L, R] c_342 = true :=
  walk_split_some (by decide +kernel) rec_c_342 (by decide +kernel) rfl (all2 W_c_333 W_c_341)

theorem W_c_343 : walk 187 [R, L, L, R, L, R, R, L, L, R, L, R, R, L] c_343 = true :=
  walk_node_of rec_c_343

theorem W_c_344 : walk 188 [R, L, L, R, L, R, R, L, L, R, L, R, R] c_344 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_343)

theorem W_c_345 : walk 189 [R, L, L, R, L, R, R, L, L, R, L, R] c_345 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_344)

theorem W_c_346 : walk 189 [R, L, L, R, L, R, R, L, L, R, L, L] c_346 = true :=
  walk_node_of rec_c_346

theorem W_c_347 : walk 190 [R, L, L, R, L, R, R, L, L, R, L] c_347 = true :=
  walk_split_some (by decide +kernel) rec_c_347 (by decide +kernel) rfl (all2 W_c_345 W_c_346)

theorem W_c_348 : walk 191 [R, L, L, R, L, R, R, L, L, R] c_348 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_347)

theorem W_c_349 : walk 192 [R, L, L, R, L, R, R, L, L] c_349 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_348)

theorem W_c_350 : walk 193 [R, L, L, R, L, R, R, L] c_350 = true :=
  walk_split_some (by decide +kernel) rec_c_350 (by decide +kernel) rfl (all2 W_c_342 W_c_349)

theorem W_c_351 : walk 194 [R, L, L, R, L, R, R] c_351 = true :=
  walk_split_some (by decide +kernel) rec_c_351 (by decide +kernel) rfl (all2 W_c_283 W_c_350)

theorem W_c_352 : walk 194 [R, L, L, R, L, R, L] c_352 = true :=
  walk_node_of rec_c_352

theorem W_c_353 : walk 195 [R, L, L, R, L, R] c_353 = true :=
  walk_split_some (by decide +kernel) rec_c_353 (by decide +kernel) rfl (all2 W_c_351 W_c_352)

theorem W_c_354 : walk 188 [R, L, L, R, L, L, R, L, L, R, L, L, R] c_354 = true :=
  walk_node_of rec_c_354

theorem W_c_355 : walk 189 [R, L, L, R, L, L, R, L, L, R, L, L] c_355 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_354)

theorem W_c_356 : walk 190 [R, L, L, R, L, L, R, L, L, R, L] c_356 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_355)

theorem W_c_357 : walk 191 [R, L, L, R, L, L, R, L, L, R] c_357 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_356)

theorem W_c_358 : walk 192 [R, L, L, R, L, L, R, L, L] c_358 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_357)

theorem W_c_359 : walk 193 [R, L, L, R, L, L, R, L] c_359 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_358)

theorem W_c_360 : walk 194 [R, L, L, R, L, L, R] c_360 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_359)

theorem W_c_361 : walk 195 [R, L, L, R, L, L] c_361 = true :=
  walk_split_none (by decide +kernel) (by decide +kernel) rfl (all1 W_c_360)

theorem W_c_362 : walk 196 [R, L, L, R, L] c_362 = true :=
  walk_split_some (by decide +kernel) rec_c_362 (by decide +kernel) rfl (all2 W_c_353 W_c_361)

theorem W_c_363 : walk 197 [R, L, L, R] c_363 = true :=
  walk_split_some (by decide +kernel) rec_c_363 (by decide +kernel) rfl (all2 W_c_275 W_c_362)

theorem W_c_364 : walk 197 [R, L, L, L] c_364 = true :=
  walk_node_of rec_c_364

theorem W_c_365 : walk 198 [R, L, L] c_365 = true :=
  walk_split_some (by decide +kernel) rec_c_365 (by decide +kernel) rfl (all2 W_c_363 W_c_364)

theorem W_c_366 : walk 199 [R, L] c_366 = true :=
  walk_split_some (by decide +kernel) rec_c_366 (by decide +kernel) rfl (all2 W_c_267 W_c_365)

theorem W_c_367 : walk 200 [R] c_367 = true :=
  walk_split_some (by decide +kernel) rec_c_367 (by decide +kernel) rfl (all2 W_c_2 W_c_366)

/-- The certificate check, proved in the kernel (no native_decide). -/
theorem checkCert_certRoot : checkCert certRoot = true := W_c_367

end TeapotUpper

namespace TeapotBridge
open TeapotUpper

theorem teapot_upper_inf_unconditional (K : ℕ → USym)
    (hKC : ∀ i, K i ≠ USym.C) (hK : Admissible K) (hex : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ DK K x = 0)
    (hs : q0 ≤ sOf (DK K)) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (1 / sOf (DK K))), DK K z = 0 →
        z = ((1 / sOf (DK K) : ℝ) : ℂ)) ∧
      analyticOrderAt (DK K) ((1 / sOf (DK K) : ℝ) : ℂ) = 1 :=
  teapot_upper_certRoot_inf checkCert_certRoot K hKC hK hex hs

theorem teapot_upper_per_unconditional (w : List USym)
    (hC : ∀ x ∈ w, x ≠ USym.C) (hadm : Admissible (perExt w)) (hex : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ DPer w x = 0)
    (hs : q0 ≤ sOf (DPer w)) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (1 / sOf (DPer w))), DPer w z = 0 →
        z = ((1 / sOf (DPer w) : ℝ) : ℂ)) ∧
      analyticOrderAt (DPer w) ((1 / sOf (DPer w) : ℝ) : ℂ) = 1 :=
  teapot_upper_certRoot_per checkCert_certRoot w hC hadm hex hs

end TeapotBridge

#print axioms TeapotUpper.checkCert_certRoot
#print axioms TeapotBridge.teapot_upper_inf_unconditional
#print axioms TeapotBridge.teapot_upper_per_unconditional
