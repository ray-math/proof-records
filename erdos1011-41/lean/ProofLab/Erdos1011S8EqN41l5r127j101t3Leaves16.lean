import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 16). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (36, true, 2), (46, true, 2), (54, true, 2), (66, true, 4), (69, true, 4), (97, true, 2), (129, true, 2), (182, true, 2), (195, true, 4), (203, true, 4), (208, true, 2), (209, true, 2), (210, true, 4), (211, true, 2), (213, true, 4), (214, true, 2), (217, true, 8), (221, true, 2), (263, true, 2), (270, true, 2), (277, true, 2), (319, true, 2), (326, true, 2), (334, true, 2), (370, true, 2), (380, true, 2), (393, true, 2), (403, true, 2), (414, true, 4), (425, true, 4), (438, true, 1), (662, true, 4), (663, true, 4), (664, true, 4), (665, true, 4), (666, true, 4), (667, true, 2), (669, true, 2), (2380, true, 2), (2383, true, 2), (2384, true, 2), (2386, false, 18), (2388, false, 20)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 7), (21, true, 3), (36, true, 3), (46, true, 3), (88, true, 3), (92, true, 7), (122, true, 5), (129, true, 3), (133, true, 2), (142, true, 5), (156, true, 3), (163, true, 3), (169, true, 10), (175, true, 2), (182, true, 5), (189, true, 2), (205, true, 1), (231, true, 1), (244, true, 2), (251, true, 4), (258, true, 6), (271, true, 1), (286, true, 2), (303, true, 1), (305, true, 1), (313, true, 5), (319, true, 4), (324, true, 5), (333, true, 4), (349, true, 5), (373, true, 4), (380, true, 4), (393, true, 8), (403, true, 4), (411, true, 5), (425, true, 4), (662, true, 7), (663, true, 8), (664, true, 10), (665, true, 5), (666, true, 5), (696, true, 1), (803, true, 2), (817, true, 1), (820, true, 1), (821, true, 3), (822, true, 5), (824, true, 1), (828, true, 2), (833, true, 4), (834, true, 4), (835, true, 5), (836, true, 4), (839, true, 5), (842, true, 3), (843, true, 3), (844, true, 7), (845, true, 4), (846, true, 5), (847, true, 4), (877, true, 2), (878, true, 2), (882, true, 2), (975, true, 1), (976, true, 2), (2379, false, 6), (2380, true, 3), (2381, true, 5), (2382, false, 35), (2383, true, 2), (2384, true, 2), (2385, true, 7), (2386, false, 30), (2387, true, 4), (2388, true, 3), (2389, false, 50)]
    [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1268, false, 2), (1270, false, 1), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1317, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
