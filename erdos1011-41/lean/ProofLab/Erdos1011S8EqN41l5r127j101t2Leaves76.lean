import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 76). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf152 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 25), (5, true, 3), (25, true, 4), (34, true, 2), (36, true, 28), (47, true, 28), (66, true, 4), (69, true, 4), (91, true, 47), (97, true, 2), (123, true, 49), (141, true, 2), (168, true, 49), (179, true, 2), (195, true, 4), (203, true, 4), (208, true, 2), (210, true, 8), (213, true, 4), (216, true, 6), (229, true, 3), (256, true, 26), (267, true, 3), (286, true, 1), (315, true, 26), (324, true, 1), (348, true, 3), (371, true, 2), (385, true, 2), (396, true, 28), (410, true, 5), (429, true, 2), (438, true, 1), (662, true, 27), (663, true, 25), (664, true, 49), (665, true, 51), (666, true, 49), (667, true, 2), (803, true, 23), (817, true, 3), (822, true, 26), (824, true, 3), (828, true, 1), (833, true, 26), (835, true, 1), (839, true, 3), (844, true, 26), (846, true, 3), (878, true, 23), (938, true, 2), (954, true, 1), (955, true, 23), (2379, true, 28), (2380, true, 4), (2381, false, 131), (2382, true, 26), (2383, true, 24), (2384, true, 21), (2385, false, 142)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (1252, false, 23), (1253, false, 23), (1254, false, 23), (1256, false, 23), (1260, false, 23), (1261, false, 23), (1262, false, 21), (1268, false, 23), (1270, false, 22), (1284, false, 23), (1288, false, 23), (1316, false, 23), (1320, false, 23), (1348, false, 23), (1352, false, 23)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf153 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (24, true, 2), (36, true, 10), (47, true, 10), (66, true, 8), (69, true, 8), (153, true, 6), (195, true, 14), (203, true, 14), (208, true, 12), (209, true, 14), (210, true, 8), (211, true, 8), (213, true, 14), (217, true, 18), (239, true, 2), (242, true, 4), (299, true, 6), (343, true, 2), (346, true, 4), (359, true, 6), (365, true, 6), (368, true, 10), (385, true, 10), (393, true, 4), (411, true, 4), (426, true, 10), (458, true, 4), (478, true, 1), (662, true, 10), (663, true, 10), (664, true, 10), (665, true, 2), (666, true, 10), (667, true, 10), (2379, true, 10), (2380, true, 10), (2381, false, 10), (2382, true, 10), (2384, true, 2), (2385, true, 10), (2386, false, 32)]
    [(102, false, 4), (108, false, 4), (116, false, 4)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
