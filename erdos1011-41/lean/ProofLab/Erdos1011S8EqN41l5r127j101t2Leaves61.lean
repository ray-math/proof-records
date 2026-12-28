import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 61). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf122 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (36, true, 2), (46, true, 2), (66, true, 4), (69, true, 4), (96, true, 2), (129, true, 2), (150, true, 2), (163, true, 2), (170, true, 2), (178, true, 4), (189, true, 2), (195, true, 4), (203, true, 4), (208, true, 2), (209, true, 2), (210, true, 4), (211, true, 2), (213, true, 4), (214, true, 2), (215, true, 8), (220, true, 2), (239, true, 2), (251, true, 2), (258, true, 2), (264, true, 2), (266, true, 4), (275, true, 4), (296, true, 2), (307, true, 2), (317, true, 2), (319, true, 2), (323, true, 4), (333, true, 4), (343, true, 2), (348, true, 2), (357, true, 2), (365, true, 4), (373, true, 2), (383, true, 4), (395, true, 4), (403, true, 4), (409, true, 6), (423, true, 6), (436, true, 1), (662, true, 2), (663, true, 4), (664, true, 4), (665, true, 4), (666, true, 4), (667, true, 2), (669, true, 2), (2379, true, 2), (2380, false, 14), (2381, true, 2), (2382, false, 14), (2383, true, 2), (2385, false, 12), (2386, false, 12), (2387, false, 28)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf123 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (5, true, 4), (21, true, 5), (36, true, 1), (39, true, 3), (46, true, 1), (88, true, 1), (92, true, 1), (97, true, 4), (129, true, 5), (133, true, 1), (141, true, 2), (156, true, 1), (163, true, 1), (168, true, 2), (175, true, 1), (182, true, 6), (189, true, 1), (239, true, 1), (244, true, 1), (251, true, 2), (256, true, 1), (267, true, 2), (275, true, 1), (319, true, 1), (326, true, 3), (333, true, 2), (348, true, 2), (357, true, 1), (368, true, 1), (373, true, 2), (384, true, 2), (392, true, 2), (403, true, 2), (414, true, 4), (423, true, 2), (662, true, 4), (663, true, 6), (664, true, 4), (665, true, 4), (666, true, 4), (803, true, 2), (819, true, 1), (820, true, 1), (821, true, 2), (822, true, 1), (824, true, 2), (825, true, 1), (834, true, 1), (835, true, 3), (836, true, 2), (839, true, 2), (840, true, 1), (841, true, 1), (842, true, 2), (843, true, 2), (844, true, 2), (845, true, 2), (846, true, 4), (847, true, 2), (850, true, 1), (851, true, 2), (868, true, 1), (922, true, 1), (958, true, 1), (2379, true, 1), (2380, false, 12), (2382, false, 5), (2383, true, 1), (2384, true, 3), (2385, false, 8), (2386, false, 26), (2387, true, 1), (2388, false, 15)]
    [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1316, false, 2), (1317, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
