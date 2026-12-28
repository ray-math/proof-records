import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 16). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 14), (21, true, 8), (36, true, 12), (46, true, 13), (88, true, 3), (92, true, 3), (122, true, 4), (129, true, 2), (142, true, 2), (150, true, 10), (156, true, 3), (160, true, 3), (170, true, 6), (182, true, 2), (195, true, 10), (203, true, 10), (209, true, 4), (210, true, 3), (211, true, 3), (213, true, 10), (215, true, 8), (217, true, 2), (241, true, 10), (244, true, 1), (251, true, 3), (258, true, 2), (298, true, 10), (313, true, 2), (319, true, 1), (326, true, 2), (332, true, 1), (345, true, 10), (349, true, 2), (357, true, 10), (368, true, 20), (373, true, 3), (380, true, 13), (395, true, 4), (403, true, 1), (414, true, 2), (423, true, 11), (478, true, 5), (662, true, 3), (663, true, 16), (664, true, 15), (665, true, 14), (666, true, 13), (667, true, 10), (803, true, 2), (820, true, 1), (821, true, 3), (822, true, 2), (833, true, 2), (834, true, 1), (835, true, 2), (836, true, 1), (839, true, 2), (842, true, 3), (843, true, 3), (844, true, 4), (845, true, 1), (846, true, 2), (847, true, 1), (877, true, 2), (878, true, 1), (887, true, 1), (975, true, 1), (976, true, 1), (2379, false, 6), (2380, true, 11), (2382, true, 6), (2383, false, 31), (2384, true, 10), (2385, true, 11), (2386, true, 11), (2387, false, 52)]
    [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 1), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 1), (1284, false, 2), (1288, false, 1), (1300, false, 1), (1316, false, 2), (1317, false, 2), (1320, false, 1), (1321, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 32), (36, true, 27), (46, true, 32), (66, true, 44), (69, true, 44), (86, true, 10), (92, true, 5), (122, true, 7), (129, true, 5), (133, true, 3), (142, true, 8), (156, true, 10), (160, true, 10), (170, true, 15), (175, true, 3), (182, true, 8), (189, true, 3), (195, true, 44), (203, true, 44), (208, true, 50), (209, true, 33), (210, true, 45), (211, true, 38), (213, true, 44), (214, true, 12), (217, true, 78), (248, true, 5), (258, true, 5), (313, true, 2), (320, true, 2), (327, true, 2), (334, true, 5), (349, true, 5), (370, true, 22), (373, true, 5), (380, true, 27), (395, true, 32), (404, true, 5), (415, true, 27), (426, true, 27), (438, true, 11), (662, true, 27), (663, true, 34), (664, true, 32), (665, true, 29), (666, true, 24), (667, true, 22), (803, true, 5), (821, true, 5), (822, true, 5), (833, true, 2), (834, true, 2), (835, true, 2), (836, true, 5), (839, true, 5), (842, true, 5), (843, true, 5), (844, true, 10), (845, true, 5), (846, true, 5), (847, true, 5), (878, true, 2), (884, true, 3), (885, true, 5), (976, true, 5), (2379, false, 30), (2380, true, 27), (2383, false, 82), (2384, true, 25), (2385, true, 30), (2386, true, 27), (2387, true, 27), (2388, false, 156)]
    [(102, false, 22), (108, false, 22), (116, false, 22), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1260, false, 5), (1261, false, 5), (1268, false, 5), (1270, false, 5), (1284, false, 5), (1288, false, 5), (1316, false, 5), (1317, false, 5), (1318, false, 3), (1324, false, 5), (1325, false, 5)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
