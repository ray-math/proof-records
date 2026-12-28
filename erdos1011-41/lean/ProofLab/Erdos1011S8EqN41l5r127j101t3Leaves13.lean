import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 13). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 14), (21, true, 10), (36, true, 8), (46, true, 8), (88, true, 4), (92, true, 8), (97, true, 2), (122, true, 8), (128, true, 6), (142, true, 4), (150, true, 4), (156, true, 4), (160, true, 4), (170, true, 12), (180, true, 6), (195, true, 4), (203, true, 4), (205, true, 6), (211, true, 4), (213, true, 4), (216, true, 4), (241, true, 5), (244, true, 8), (251, true, 10), (258, true, 8), (267, true, 2), (275, true, 1), (298, true, 4), (303, true, 6), (305, true, 6), (313, true, 6), (319, true, 2), (324, true, 4), (332, true, 2), (345, true, 4), (349, true, 2), (357, true, 5), (368, true, 9), (373, true, 10), (380, true, 14), (393, true, 10), (403, true, 2), (411, true, 4), (423, true, 6), (478, true, 2), (662, true, 10), (663, true, 18), (664, true, 16), (665, true, 14), (666, true, 14), (667, true, 4), (696, true, 6), (803, true, 2), (819, true, 1), (820, true, 2), (821, true, 4), (822, true, 2), (824, true, 2), (825, true, 1), (834, true, 2), (835, true, 4), (836, true, 2), (839, true, 2), (840, true, 1), (841, true, 1), (842, true, 4), (843, true, 4), (844, true, 4), (845, true, 2), (846, true, 4), (847, true, 2), (850, true, 1), (868, true, 1), (877, true, 2), (958, true, 1), (975, true, 2), (976, true, 1), (2379, false, 26), (2380, true, 6), (2381, true, 8), (2382, false, 68), (2383, false, 28), (2384, true, 12), (2385, true, 4), (2386, true, 8), (2387, false, 46)]
    [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (21, true, 6), (36, true, 6), (46, true, 6), (97, true, 2), (129, true, 2), (150, true, 6), (179, true, 2), (195, true, 6), (203, true, 6), (209, true, 2), (210, true, 2), (211, true, 2), (213, true, 6), (215, true, 6), (220, true, 2), (241, true, 6), (264, true, 2), (267, true, 2), (275, true, 2), (298, true, 6), (319, true, 2), (326, true, 2), (332, true, 2), (345, true, 4), (346, true, 2), (357, true, 6), (368, true, 12), (380, true, 6), (407, true, 2), (418, true, 2), (423, true, 8), (478, true, 3), (662, true, 2), (663, true, 8), (664, true, 8), (665, true, 8), (666, true, 8), (667, true, 6), (669, true, 2), (2380, true, 6), (2383, false, 38), (2385, true, 6), (2387, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
