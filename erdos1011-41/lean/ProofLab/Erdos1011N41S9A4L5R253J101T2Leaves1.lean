import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse1)
    (cert := [(12, true, 1), (15, true, 1), (16, true, 1), (60, true, 1), (92, false, 1), (93, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse1)
    (cert := [(0, true, 92), (1, true, 331), (2, true, 331), (3, true, 92), (4, true, 358), (5, true, 331), (6, true, 27), (7, true, 179), (8, true, 179), (9, true, 358), (10, true, 179), (11, true, 92), (13, true, 331), (14, true, 385), (17, true, 27), (18, true, 27), (19, true, 92), (20, true, 92), (21, true, 46), (22, true, 9), (23, true, 83), (24, true, 92), (25, true, 154), (26, true, 179), (27, true, 198), (28, true, 141), (29, true, 198), (30, true, 179), (31, true, 198), (32, true, 141), (33, true, 198), (34, true, 127), (35, true, 231), (36, true, 46), (37, true, 46), (38, true, 331), (39, true, 27), (40, true, 46), (41, true, 46), (42, true, 54), (43, true, 304), (44, true, 193), (45, true, 165), (46, true, 358), (47, true, 179), (48, true, 198), (49, true, 141), (50, true, 198), (51, true, 358), (52, true, 358), (53, true, 46), (54, true, 46), (55, true, 46), (56, true, 28), (57, true, 18), (58, true, 46), (59, true, 179), (60, true, 423), (61, true, 423), (62, true, 423), (63, true, 65), (64, true, 423), (65, true, 331), (66, true, 92), (67, true, 46), (68, true, 46), (69, true, 46), (70, true, 46), (71, true, 46), (72, true, 46), (73, true, 46), (74, true, 46), (75, true, 46), (76, true, 46), (77, true, 46), (78, true, 46), (79, true, 46), (80, true, 46), (81, true, 46), (85, false, 27), (86, false, 154), (88, false, 119), (89, false, 46), (92, true, 716)])
    (bcert := [(1126, false, 46), (1134, false, 46), (1142, false, 46), (1158, false, 46), (1190, false, 46), (1222, false, 46), (1254, false, 46), (1262, false, 46), (1270, false, 46), (1380, false, 46), (1381, false, 46), (1384, false, 46), (1385, false, 46), (1388, false, 46), (1396, false, 46), (1412, false, 46), (1413, false, 46), (1416, false, 46), (1417, false, 46), (1444, false, 46), (1445, false, 46), (1448, false, 46), (1449, false, 46), (1476, false, 46), (1477, false, 46), (1480, false, 46), (1508, false, 46), (1516, false, 46), (1524, false, 46)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
