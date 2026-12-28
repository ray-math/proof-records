import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 13). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 2), (36, true, 1), (46, true, 2), (47, true, 2), (48, true, 1), (88, true, 2), (92, true, 1), (117, true, 2), (123, true, 1), (160, true, 2), (171, true, 1), (244, true, 1), (248, true, 2), (258, true, 1), (301, true, 1), (308, true, 2), (315, true, 1), (374, true, 1), (384, true, 2), (395, true, 1), (662, true, 1), (663, true, 1), (664, true, 2), (665, true, 2), (666, true, 3), (803, true, 1), (820, true, 1), (821, true, 2), (822, true, 1), (831, true, 1), (832, true, 2), (833, true, 1), (842, true, 1), (843, true, 2), (844, true, 1), (874, true, 1), (877, true, 1), (981, true, 1), (2379, false, 6), (2380, true, 1), (2381, true, 2), (2382, true, 1), (2383, false, 10), (2384, false, 9)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1300, false, 1), (1316, false, 1), (1332, false, 1), (1348, false, 1), (1364, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 18), (21, true, 8), (36, true, 7), (46, true, 7), (54, true, 6), (88, true, 5), (92, true, 15), (97, true, 1), (117, true, 4), (122, true, 15), (128, true, 2), (142, true, 1), (153, true, 2), (156, true, 1), (160, true, 5), (170, true, 16), (180, true, 2), (195, true, 2), (203, true, 2), (205, true, 14), (211, true, 2), (213, true, 2), (217, true, 5), (229, true, 1), (231, true, 2), (241, true, 2), (244, true, 18), (248, true, 19), (258, true, 18), (270, true, 4), (286, true, 3), (299, true, 2), (303, true, 18), (310, true, 18), (317, true, 18), (321, true, 1), (328, true, 5), (335, true, 1), (346, true, 2), (353, true, 4), (360, true, 2), (371, true, 4), (373, true, 19), (384, true, 21), (395, true, 19), (407, true, 1), (411, true, 5), (429, true, 3), (478, true, 1), (662, true, 18), (663, true, 19), (664, true, 23), (665, true, 20), (666, true, 22), (667, true, 2), (696, true, 14), (800, true, 3), (803, true, 1), (820, true, 1), (821, true, 2), (822, true, 1), (824, true, 1), (831, true, 1), (832, true, 1), (833, true, 1), (834, true, 1), (835, true, 2), (836, true, 1), (839, true, 1), (842, true, 2), (843, true, 2), (844, true, 2), (845, true, 1), (846, true, 2), (847, true, 1), (850, true, 1), (877, true, 1), (976, true, 1), (981, true, 1), (2379, false, 40), (2380, true, 6), (2381, true, 17), (2382, true, 17), (2383, false, 137), (2384, true, 2), (2385, false, 83), (2386, false, 26)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1), (1317, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
