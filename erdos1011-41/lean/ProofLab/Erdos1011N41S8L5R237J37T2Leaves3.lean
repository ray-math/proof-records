import ProofLab.Erdos1011N41S8L5R237J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse3)
    (cert := [(0, true, 573), (1, true, 155), (2, true, 155), (3, true, 91), (4, true, 181), (5, true, 422), (6, true, 342), (7, true, 5), (8, true, 60), (9, true, 241), (10, true, 417), (11, true, 417), (12, true, 417), (13, true, 241), (14, true, 76), (15, true, 241), (16, true, 209), (17, true, 257), (18, true, 257), (19, true, 176), (20, true, 76), (21, true, 76), (22, true, 251), (23, true, 80), (24, true, 96), (25, true, 241), (26, true, 422), (27, true, 497), (28, true, 76), (29, true, 241), (30, true, 364), (31, true, 102), (32, true, 257), (33, true, 176), (34, true, 76), (35, true, 76), (36, true, 5), (37, true, 246), (38, true, 176), (39, true, 76), (40, true, 482), (41, true, 76), (42, true, 39), (43, true, 37), (44, true, 75), (45, true, 176), (46, true, 65), (47, true, 156), (48, true, 573), (49, true, 422), (50, true, 226), (51, true, 75), (52, true, 75), (53, true, 75), (54, true, 75), (55, true, 151), (56, true, 76), (57, true, 75), (58, true, 422), (59, true, 497)])
    (bcert := [(1126, false, 151), (1134, false, 151), (1140, false, 75), (1144, false, 75), (1158, false, 151), (1172, false, 75), (1176, false, 75), (1190, false, 151), (1198, false, 151), (1204, false, 75), (1222, false, 76), (1254, false, 151), (1262, false, 151), (1268, false, 75), (1286, false, 76), (1318, false, 151), (1326, false, 151), (1332, false, 75), (1350, false, 76)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
