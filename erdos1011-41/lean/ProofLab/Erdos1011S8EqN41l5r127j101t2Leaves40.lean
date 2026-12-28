import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 40). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (21, true, 2), (36, true, 2), (91, true, 2), (122, true, 2), (150, true, 2), (171, true, 2), (195, true, 2), (203, true, 2), (207, true, 2), (211, true, 2), (213, true, 2), (217, true, 2), (242, true, 2), (245, true, 2), (248, true, 2), (259, true, 2), (299, true, 2), (302, true, 2), (309, true, 2), (316, true, 2), (345, true, 2), (359, true, 2), (370, true, 4), (375, true, 2), (386, true, 4), (397, true, 2), (424, true, 2), (478, true, 1), (662, true, 2), (663, true, 4), (664, true, 4), (665, true, 4), (666, true, 4), (667, true, 2), (696, true, 2), (2380, true, 2), (2381, true, 2), (2382, true, 4), (2383, true, 2), (2384, true, 2), (2385, true, 2), (2386, false, 22), (2387, false, 8)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 42), (21, true, 2), (36, true, 18), (51, true, 14), (66, true, 28), (69, true, 28), (86, true, 12), (91, true, 14), (98, true, 4), (102, true, 2), (117, true, 12), (122, true, 16), (128, true, 4), (142, true, 2), (160, true, 12), (169, true, 16), (174, true, 2), (180, true, 6), (188, true, 2), (195, true, 28), (203, true, 28), (205, true, 28), (211, true, 42), (213, true, 28), (214, true, 11), (215, true, 13), (216, true, 13), (217, true, 27), (245, true, 14), (248, true, 28), (259, true, 14), (269, true, 2), (302, true, 16), (305, true, 28), (313, true, 16), (324, true, 2), (349, true, 2), (371, true, 14), (375, true, 16), (380, true, 42), (397, true, 30), (411, true, 18), (424, true, 14), (438, true, 7), (662, true, 32), (663, true, 34), (664, true, 28), (665, true, 30), (666, true, 44), (667, true, 14), (694, true, 12), (696, true, 14), (803, true, 2), (810, true, 2), (821, true, 2), (824, true, 2), (831, true, 2), (832, true, 2), (833, true, 2), (835, true, 2), (839, true, 2), (842, true, 2), (843, true, 2), (844, true, 2), (846, true, 4), (895, true, 2), (957, true, 2), (959, true, 2), (2379, false, 148), (2380, true, 16), (2383, true, 16), (2384, true, 16), (2385, true, 26), (2386, false, 160), (2387, true, 28), (2388, false, 68)]
    [(102, false, 14), (108, false, 14), (116, false, 14), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1300, false, 2), (1316, false, 2), (1317, false, 2), (1320, false, 2), (1321, false, 2), (1332, false, 2), (1336, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
