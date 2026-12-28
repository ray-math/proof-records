import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 11). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 26), (21, true, 4), (25, true, 22), (34, true, 14), (35, true, 10), (36, true, 18), (46, true, 18), (47, true, 18), (66, true, 36), (69, true, 36), (86, true, 4), (91, true, 4), (117, true, 4), (122, true, 4), (160, true, 4), (169, true, 4), (195, true, 36), (203, true, 36), (205, true, 4), (208, true, 18), (210, true, 76), (213, true, 36), (214, true, 14), (216, true, 68), (248, true, 4), (257, true, 4), (305, true, 4), (314, true, 4), (370, true, 2), (371, true, 16), (380, true, 22), (394, true, 22), (412, true, 18), (424, true, 4), (425, true, 4), (428, true, 10), (438, true, 9), (662, true, 22), (663, true, 22), (664, true, 22), (665, true, 22), (666, true, 26), (667, true, 18), (694, true, 4), (695, true, 4), (2379, false, 28), (2380, true, 22), (2381, false, 224)]
    [(102, false, 18), (108, false, 18), (116, false, 18)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 69), (21, true, 76), (30, true, 41), (31, true, 7), (36, true, 42), (47, true, 7), (54, true, 10), (56, true, 7), (66, true, 28), (69, true, 28), (86, true, 34), (96, true, 63), (117, true, 31), (127, true, 66), (141, true, 3), (156, true, 3), (160, true, 34), (168, true, 3), (178, true, 66), (195, true, 28), (203, true, 28), (211, true, 42), (213, true, 28), (215, true, 42), (229, true, 2), (244, true, 2), (248, true, 33), (256, true, 2), (266, true, 34), (305, true, 30), (323, true, 34), (348, true, 2), (368, true, 7), (370, true, 7), (373, true, 2), (380, true, 47), (392, true, 16), (410, true, 48), (425, true, 14), (438, true, 7), (662, true, 70), (663, true, 73), (664, true, 103), (665, true, 100), (666, true, 101), (667, true, 7), (803, true, 32), (817, true, 2), (820, true, 2), (821, true, 33), (822, true, 2), (824, true, 34), (832, true, 30), (835, true, 34), (839, true, 2), (842, true, 2), (843, true, 33), (844, true, 2), (846, true, 34), (850, true, 31), (851, true, 31), (958, true, 1), (975, true, 3), (982, true, 31), (2379, false, 202), (2380, true, 10), (2381, true, 42), (2382, false, 374), (2383, false, 110)]
    [(102, false, 14), (108, false, 14), (116, false, 14), (1252, false, 32), (1253, false, 32), (1254, false, 32), (1256, false, 32), (1260, false, 32), (1261, false, 1), (1262, false, 32), (1268, false, 32), (1270, false, 29), (1272, false, 1), (1284, false, 32), (1285, false, 1), (1288, false, 31), (1316, false, 32), (1317, false, 1), (1318, false, 1), (1320, false, 31), (1324, false, 1), (1326, false, 1), (1348, false, 32), (1349, false, 1), (1352, false, 31)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
