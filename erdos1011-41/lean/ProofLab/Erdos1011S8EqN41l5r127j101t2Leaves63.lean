import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 63). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 22), (21, true, 4), (36, true, 26), (46, true, 22), (97, true, 4), (129, true, 4), (152, true, 22), (179, true, 4), (195, true, 22), (203, true, 22), (206, true, 4), (209, true, 22), (213, true, 22), (215, true, 22), (229, true, 4), (239, true, 22), (244, true, 4), (250, true, 4), (258, true, 4), (267, true, 4), (288, true, 4), (296, true, 22), (303, true, 4), (307, true, 4), (317, true, 4), (326, true, 4), (343, true, 22), (348, true, 4), (359, true, 22), (365, true, 44), (373, true, 4), (383, true, 26), (395, true, 4), (410, true, 2), (414, true, 2), (425, true, 12), (429, true, 10), (478, true, 11), (662, true, 26), (663, true, 26), (665, true, 22), (666, true, 26), (667, true, 22), (778, true, 4), (2379, true, 22), (2380, false, 16), (2381, true, 22), (2382, false, 126), (2383, true, 22), (2384, true, 4), (2385, true, 26)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1442), (21, true, 1670), (36, true, 1748), (46, true, 926), (47, true, 248), (54, true, 372), (66, true, 900), (69, true, 900), (88, true, 274), (92, true, 202), (96, true, 1846), (123, true, 202), (127, true, 2120), (141, true, 274), (149, true, 32), (156, true, 274), (163, true, 306), (170, true, 508), (178, true, 2152), (189, true, 32), (195, true, 900), (203, true, 900), (210, true, 776), (211, true, 574), (213, true, 900), (215, true, 1350), (229, true, 72), (241, true, 32), (244, true, 274), (251, true, 306), (258, true, 306), (266, true, 1128), (275, true, 32), (298, true, 32), (310, true, 32), (317, true, 32), (323, true, 1128), (332, true, 32), (346, true, 32), (348, true, 104), (357, true, 32), (368, true, 290), (371, true, 192), (373, true, 306), (384, true, 756), (395, true, 756), (406, true, 32), (409, true, 1578), (428, true, 418), (429, true, 64), (436, true, 16), (438, true, 209), (662, true, 2296), (663, true, 2570), (664, true, 1950), (665, true, 1676), (666, true, 2498), (667, true, 450), (803, true, 1024), (817, true, 72), (820, true, 274), (821, true, 274), (822, true, 274), (824, true, 1096), (835, true, 1096), (839, true, 72), (842, true, 274), (843, true, 274), (844, true, 274), (846, true, 1096), (850, true, 202), (851, true, 822), (955, true, 202), (958, true, 822), (975, true, 274), (2379, true, 652), (2380, false, 4744), (2381, true, 450), (2382, true, 724), (2383, false, 11752)]
    [(102, false, 450), (108, false, 450), (116, false, 450), (1252, false, 1024), (1253, false, 1024), (1254, false, 1024), (1256, false, 1024), (1260, false, 1024), (1261, false, 202), (1262, false, 1024), (1268, false, 1024), (1270, false, 750), (1272, false, 822), (1284, false, 1024), (1285, false, 822), (1288, false, 202), (1316, false, 1024), (1317, false, 822), (1318, false, 202), (1320, false, 202), (1348, false, 1024), (1349, false, 822), (1352, false, 202)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
