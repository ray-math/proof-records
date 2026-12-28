import ProofLab.Erdos1011N41S8L5R127J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J97t2_sparse0)
    (cert := [(0, true, 222), (1, true, 8), (2, true, 218), (3, true, 214), (4, true, 8), (5, true, 222), (6, true, 222), (7, true, 4), (8, true, 4), (9, true, 12), (10, true, 4), (11, true, 8), (12, true, 12), (13, true, 4), (14, true, 222), (15, true, 222), (16, true, 222), (17, true, 218), (18, true, 2), (19, true, 2), (20, true, 222), (21, true, 222), (22, true, 218), (23, true, 2), (24, true, 2), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 2), (29, true, 12), (30, true, 12), (31, true, 12), (32, true, 2), (33, true, 12), (34, true, 86), (35, true, 148), (36, true, 12), (37, true, 12), (38, true, 112), (39, true, 122), (40, true, 12), (41, true, 186), (42, true, 48), (43, true, 12), (44, true, 12), (45, true, 14), (46, true, 12), (47, true, 12), (48, true, 99), (49, true, 214), (50, true, 226), (51, true, 226), (52, true, 222), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1316, false, 2), (1317, false, 2), (1348, false, 2), (1349, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
