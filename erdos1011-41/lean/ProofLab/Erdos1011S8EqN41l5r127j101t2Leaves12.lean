import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 12). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (21, true, 10), (31, true, 2), (36, true, 6), (46, true, 6), (47, true, 2), (54, true, 2), (66, true, 4), (69, true, 4), (88, true, 4), (96, true, 8), (117, true, 4), (127, true, 8), (160, true, 4), (178, true, 8), (195, true, 4), (203, true, 4), (211, true, 6), (213, true, 4), (215, true, 6), (248, true, 4), (266, true, 4), (305, true, 4), (323, true, 4), (370, true, 2), (384, true, 6), (395, true, 2), (409, true, 6), (423, true, 2), (438, true, 1), (662, true, 10), (663, true, 10), (664, true, 14), (665, true, 14), (666, true, 14), (667, true, 2), (803, true, 4), (821, true, 4), (824, true, 4), (832, true, 4), (835, true, 4), (843, true, 4), (846, true, 4), (850, true, 4), (851, true, 4), (982, true, 4), (2379, false, 14), (2380, true, 2), (2381, true, 6), (2382, false, 48), (2383, true, 2), (2384, false, 16)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1320, false, 4), (1348, false, 4), (1352, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 868), (21, true, 1192), (31, true, 14), (36, true, 842), (47, true, 182), (53, true, 182), (66, true, 336), (69, true, 336), (86, true, 14), (96, true, 1332), (117, true, 14), (127, true, 1332), (154, true, 28), (160, true, 28), (178, true, 1332), (188, true, 14), (195, true, 350), (203, true, 350), (211, true, 518), (213, true, 350), (215, true, 518), (241, true, 28), (248, true, 28), (263, true, 12), (266, true, 672), (277, true, 26), (299, true, 28), (305, true, 28), (320, true, 12), (323, true, 672), (334, true, 26), (346, true, 28), (349, true, 14), (357, true, 28), (368, true, 126), (371, true, 84), (378, true, 14), (380, true, 210), (393, true, 154), (400, true, 28), (404, true, 26), (409, true, 854), (426, true, 208), (438, true, 77), (457, true, 14), (662, true, 1514), (663, true, 1514), (664, true, 882), (665, true, 882), (666, true, 1500), (667, true, 182), (803, true, 660), (821, true, 14), (823, true, 12), (824, true, 672), (825, true, 12), (832, true, 14), (834, true, 12), (835, true, 672), (836, true, 12), (843, true, 14), (845, true, 12), (846, true, 672), (847, true, 12), (850, true, 26), (851, true, 660), (958, true, 646), (982, true, 14), (2379, false, 140), (2380, true, 182), (2381, true, 518), (2382, false, 6880), (2383, true, 182), (2384, true, 182)]
    [(102, false, 168), (108, false, 168), (116, false, 168), (1252, false, 660), (1253, false, 660), (1254, false, 660), (1256, false, 660), (1260, false, 660), (1262, false, 660), (1268, false, 660), (1270, false, 660), (1272, false, 634), (1284, false, 660), (1285, false, 646), (1288, false, 14), (1316, false, 660), (1317, false, 646), (1320, false, 14), (1348, false, 660), (1349, false, 646), (1352, false, 14)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
