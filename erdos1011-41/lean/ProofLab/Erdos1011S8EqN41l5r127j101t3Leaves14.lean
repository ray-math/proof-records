import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 14). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 28), (21, true, 34), (36, true, 24), (46, true, 28), (47, true, 28), (66, true, 12), (69, true, 12), (86, true, 22), (96, true, 18), (117, true, 22), (127, true, 18), (163, true, 22), (178, true, 18), (195, true, 12), (203, true, 12), (211, true, 18), (213, true, 12), (215, true, 22), (229, true, 4), (244, true, 4), (248, true, 16), (258, true, 4), (266, true, 16), (286, true, 4), (301, true, 4), (305, true, 16), (315, true, 4), (323, true, 16), (348, true, 2), (349, true, 2), (370, true, 6), (373, true, 4), (385, true, 22), (395, true, 10), (409, true, 22), (429, true, 6), (438, true, 3), (662, true, 24), (663, true, 24), (664, true, 30), (665, true, 30), (666, true, 46), (667, true, 6), (692, true, 4), (803, true, 12), (821, true, 12), (824, true, 12), (832, true, 12), (835, true, 12), (843, true, 12), (846, true, 12), (850, true, 12), (873, true, 6), (959, true, 6), (982, true, 12), (2379, false, 70), (2380, true, 16), (2381, true, 18), (2382, false, 66), (2383, true, 22), (2384, false, 52), (2385, false, 136)]
    [(102, false, 6), (108, false, 6), (116, false, 6), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1260, false, 12), (1261, false, 6), (1262, false, 12), (1268, false, 12), (1270, false, 6), (1284, false, 12), (1288, false, 12), (1316, false, 12), (1320, false, 12), (1348, false, 12), (1352, false, 12)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 286), (36, true, 30), (46, true, 50), (47, true, 50), (66, true, 48), (69, true, 48), (86, true, 20), (92, true, 236), (117, true, 20), (123, true, 236), (152, true, 6), (163, true, 20), (170, true, 236), (195, true, 54), (203, true, 54), (205, true, 236), (208, true, 24), (209, true, 26), (210, true, 76), (213, true, 54), (217, true, 98), (229, true, 20), (242, true, 6), (244, true, 256), (248, true, 256), (258, true, 256), (270, true, 20), (286, true, 20), (299, true, 6), (301, true, 256), (305, true, 256), (315, true, 256), (327, true, 20), (345, true, 6), (348, true, 10), (349, true, 10), (359, true, 6), (370, true, 12), (371, true, 24), (373, true, 256), (385, true, 286), (395, true, 280), (415, true, 44), (426, true, 30), (438, true, 12), (478, true, 3), (662, true, 266), (663, true, 266), (664, true, 260), (665, true, 266), (666, true, 286), (667, true, 30), (692, true, 20), (696, true, 236), (2379, false, 758), (2380, true, 50), (2381, true, 160), (2382, false, 1560), (2383, true, 50), (2384, false, 1054), (2385, true, 218)]
    [(102, false, 24), (108, false, 24), (116, false, 24)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
