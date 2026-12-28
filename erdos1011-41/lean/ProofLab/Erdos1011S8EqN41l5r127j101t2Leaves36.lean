import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 36). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 68), (21, true, 64), (36, true, 30), (47, true, 30), (66, true, 4), (69, true, 4), (98, true, 38), (102, true, 48), (129, true, 62), (133, true, 24), (151, true, 6), (160, true, 2), (175, true, 24), (181, true, 62), (189, true, 50), (195, true, 8), (203, true, 8), (205, true, 24), (211, true, 10), (213, true, 8), (215, true, 10), (242, true, 6), (248, true, 26), (262, true, 14), (269, true, 38), (276, true, 40), (299, true, 6), (305, true, 26), (326, true, 38), (333, true, 16), (346, true, 6), (349, true, 2), (360, true, 6), (371, true, 12), (375, true, 2), (380, true, 32), (393, true, 4), (403, true, 16), (414, true, 42), (424, true, 46), (457, true, 2), (478, true, 1), (662, true, 44), (663, true, 62), (664, true, 20), (665, true, 44), (666, true, 68), (667, true, 6), (803, true, 24), (810, true, 24), (821, true, 24), (823, true, 14), (824, true, 38), (825, true, 38), (832, true, 24), (835, true, 38), (836, true, 14), (843, true, 24), (845, true, 14), (846, true, 38), (847, true, 38), (850, true, 14), (858, true, 24), (901, true, 24), (959, true, 24), (2379, false, 104), (2380, true, 30), (2381, true, 36), (2382, true, 16), (2383, true, 54), (2384, true, 54), (2385, false, 296), (2386, true, 46), (2387, true, 30), (2388, false, 280)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1257, false, 24), (1260, false, 24), (1262, false, 24), (1268, false, 24), (1272, false, 10), (1284, false, 24), (1316, false, 24), (1332, false, 10), (1348, false, 24)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (24, true, 2), (36, true, 2), (47, true, 2), (152, true, 2), (195, true, 2), (203, true, 2), (209, true, 2), (213, true, 2), (215, true, 2), (242, true, 2), (299, true, 2), (345, true, 2), (359, true, 2), (370, true, 4), (380, true, 2), (425, true, 2), (478, true, 1), (662, true, 2), (663, true, 2), (666, true, 2), (667, true, 2), (2380, true, 2), (2383, true, 2), (2384, true, 2), (2385, false, 2), (2387, true, 2), (2388, true, 2), (2389, false, 8)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
