import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 71). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf142 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 26), (21, true, 24), (30, true, 6), (36, true, 16), (47, true, 10), (53, true, 4), (66, true, 12), (69, true, 12), (98, true, 30), (119, true, 4), (127, true, 26), (142, true, 4), (157, true, 4), (164, true, 4), (171, true, 4), (178, true, 30), (195, true, 12), (203, true, 12), (210, true, 4), (211, true, 14), (213, true, 12), (215, true, 18), (262, true, 10), (266, true, 20), (276, true, 10), (308, true, 4), (321, true, 6), (323, true, 16), (332, true, 6), (349, true, 2), (352, true, 2), (365, true, 6), (374, true, 4), (385, true, 10), (396, true, 10), (402, true, 10), (413, true, 26), (424, true, 16), (438, true, 3), (662, true, 36), (663, true, 32), (664, true, 26), (665, true, 30), (666, true, 32), (667, true, 6), (803, true, 10), (823, true, 10), (824, true, 20), (825, true, 10), (832, true, 4), (834, true, 6), (835, true, 16), (836, true, 6), (839, true, 4), (842, true, 4), (843, true, 4), (844, true, 4), (845, true, 10), (846, true, 20), (847, true, 10), (850, true, 10), (851, true, 10), (958, true, 6), (964, true, 4), (2379, true, 6), (2380, true, 6), (2381, false, 48), (2382, false, 106), (2383, true, 10), (2384, false, 122)]
    [(102, false, 6), (108, false, 6), (116, false, 6), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1284, false, 10), (1285, false, 10), (1316, false, 10), (1317, false, 6), (1320, false, 4), (1348, false, 6), (1349, false, 6)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf143 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (36, true, 1), (47, true, 1), (48, true, 1), (91, true, 2), (98, true, 1), (123, true, 3), (141, true, 1), (168, true, 3), (181, true, 1), (256, true, 1), (262, true, 1), (269, true, 1), (276, true, 1), (301, true, 1), (308, true, 1), (315, true, 2), (348, true, 1), (374, true, 1), (385, true, 1), (396, true, 2), (402, true, 1), (413, true, 1), (424, true, 1), (662, true, 3), (663, true, 2), (664, true, 2), (665, true, 3), (666, true, 2), (803, true, 1), (822, true, 1), (823, true, 1), (824, true, 1), (825, true, 1), (831, true, 1), (832, true, 1), (833, true, 2), (839, true, 1), (842, true, 1), (843, true, 1), (844, true, 2), (845, true, 1), (846, true, 1), (847, true, 1), (877, true, 1), (878, true, 1), (937, true, 1), (2379, true, 1), (2380, true, 1), (2381, false, 12), (2382, false, 8), (2383, true, 2), (2384, true, 2), (2385, false, 8)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1285, false, 1), (1316, false, 1), (1320, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
