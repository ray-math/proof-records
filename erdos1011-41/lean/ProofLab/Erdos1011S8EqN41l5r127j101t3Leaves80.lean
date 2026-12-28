import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 80). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf160 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 66), (21, true, 10), (36, true, 54), (47, true, 54), (66, true, 44), (69, true, 44), (88, true, 22), (91, true, 8), (96, true, 46), (119, true, 24), (123, true, 8), (127, true, 44), (142, true, 2), (157, true, 2), (164, true, 24), (171, true, 10), (178, true, 46), (195, true, 44), (203, true, 44), (209, true, 36), (211, true, 30), (213, true, 44), (215, true, 66), (229, true, 8), (253, true, 22), (256, true, 6), (260, true, 2), (266, true, 32), (286, true, 10), (301, true, 2), (308, true, 24), (315, true, 10), (323, true, 32), (349, true, 10), (371, true, 22), (374, true, 2), (385, true, 46), (396, true, 32), (409, true, 54), (423, true, 22), (438, true, 11), (662, true, 68), (663, true, 66), (664, true, 96), (665, true, 98), (666, true, 96), (667, true, 22), (803, true, 22), (817, true, 8), (821, true, 22), (822, true, 8), (824, true, 32), (828, true, 10), (831, true, 2), (832, true, 24), (833, true, 10), (835, true, 32), (839, true, 10), (842, true, 2), (843, true, 24), (844, true, 10), (846, true, 32), (850, true, 22), (851, true, 22), (954, true, 8), (963, true, 2), (982, true, 22), (2379, true, 30), (2380, true, 22), (2381, true, 32), (2382, true, 52), (2383, false, 216), (2384, false, 342)]
    [(102, false, 22), (108, false, 22), (116, false, 22), (1252, false, 22), (1253, false, 22), (1254, false, 22), (1256, false, 22), (1260, false, 22), (1262, false, 22), (1268, false, 22), (1270, false, 12), (1284, false, 22), (1288, false, 22), (1316, false, 22), (1320, false, 22), (1348, false, 22), (1352, false, 22)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf161 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 50), (36, true, 30), (47, true, 30), (66, true, 36), (69, true, 36), (97, true, 20), (128, true, 20), (152, true, 12), (179, true, 10), (180, true, 10), (195, true, 48), (203, true, 48), (208, true, 21), (209, true, 35), (210, true, 29), (211, true, 23), (213, true, 48), (214, true, 6), (217, true, 72), (221, true, 20), (242, true, 12), (263, true, 20), (270, true, 20), (277, true, 20), (299, true, 12), (320, true, 20), (327, true, 20), (334, true, 20), (345, true, 12), (359, true, 6), (360, true, 6), (368, true, 30), (371, true, 12), (384, true, 12), (385, true, 18), (395, true, 18), (404, true, 20), (415, true, 38), (426, true, 50), (438, true, 9), (478, true, 6), (662, true, 50), (663, true, 50), (664, true, 38), (665, true, 50), (666, true, 50), (667, true, 30), (669, true, 20), (2379, true, 30), (2381, true, 30), (2382, true, 30), (2383, false, 18), (2385, false, 332)]
    [(102, false, 18), (108, false, 18), (116, false, 18)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
