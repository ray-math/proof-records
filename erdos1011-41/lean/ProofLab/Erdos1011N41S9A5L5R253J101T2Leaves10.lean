import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse10)
    (cert := [(0, true, 230), (1, true, 196), (2, true, 170), (3, true, 170), (4, true, 170), (5, true, 34), (6, true, 34), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 34), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 10), (15, true, 50), (16, true, 230), (17, true, 230), (18, true, 230), (19, true, 60), (20, true, 40), (21, true, 20), (22, true, 170), (23, true, 170), (24, true, 34), (25, true, 204), (26, true, 34), (27, true, 68), (28, true, 136), (29, true, 60), (30, true, 170), (31, true, 40), (32, true, 20), (33, true, 170), (34, true, 30), (35, true, 30), (36, true, 60), (37, true, 34), (38, true, 136), (39, true, 26), (40, true, 42), (41, true, 128), (42, true, 94), (43, true, 68), (44, true, 68), (45, true, 60), (46, true, 60), (47, true, 10), (48, true, 50), (49, true, 60), (50, true, 34), (51, true, 51), (52, true, 230), (53, true, 170), (54, true, 230), (55, true, 170), (56, true, 170), (57, true, 170), (58, true, 120), (59, true, 60), (60, true, 60), (61, true, 60), (62, true, 60), (63, true, 60), (64, true, 60), (65, true, 60), (66, true, 60), (67, true, 60), (68, true, 60), (69, true, 60), (70, true, 170), (71, true, 170), (73, true, 170), (74, true, 222), (75, true, 690)])
    (bcert := [(1126, false, 60), (1134, false, 60), (1142, false, 60), (1158, false, 60), (1166, false, 60), (1190, false, 60), (1198, false, 60), (1206, false, 60), (1254, false, 60), (1262, false, 60), (1270, false, 60), (1318, false, 60), (1326, false, 60), (1334, false, 60), (1380, false, 60), (1381, false, 60), (1384, false, 60), (1385, false, 60), (1388, false, 60), (1389, false, 60), (1396, false, 60), (1412, false, 60), (1413, false, 60), (1416, false, 60), (1417, false, 60), (1420, false, 60), (1421, false, 60), (1444, false, 60), (1452, false, 60), (1460, false, 60), (1508, false, 60), (1516, false, 60), (1524, false, 60), (1572, false, 60), (1580, false, 60), (1588, false, 60)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
