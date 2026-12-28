import ProofLab.Erdos1011N41S8L5R237J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse2)
    (cert := [(0, true, 99), (1, true, 40), (4, true, 37), (5, true, 47), (6, true, 77), (7, true, 49), (8, true, 89), (9, true, 19), (11, true, 3), (12, true, 40), (14, true, 77), (15, true, 10), (16, true, 77), (17, true, 77), (18, true, 40), (19, true, 10), (20, true, 40), (21, true, 26), (22, true, 47), (23, true, 47), (24, true, 37), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 49), (29, true, 9), (30, true, 28), (31, true, 77), (32, true, 40), (33, true, 152), (36, true, 10), (37, true, 40), (38, true, 73), (40, true, 47), (41, true, 37), (42, true, 10), (43, true, 10), (44, true, 4), (45, true, 6), (46, true, 49), (47, true, 37), (48, true, 10), (49, true, 80), (50, true, 10), (51, true, 7), (52, true, 3), (53, true, 10), (54, true, 12), (55, true, 37), (56, true, 3), (58, true, 22), (59, true, 99), (60, true, 77), (61, true, 10), (62, true, 24), (63, true, 12), (64, true, 12), (65, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (69, false, 152), (70, true, 77)])
    (bcert := [(1126, false, 12), (1134, false, 12), (1140, false, 12), (1144, false, 12), (1158, false, 12), (1172, false, 12), (1176, false, 12), (1190, false, 12), (1198, false, 12), (1204, false, 12), (1254, false, 12), (1262, false, 12), (1268, false, 12), (1318, false, 12), (1326, false, 12), (1332, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse2)
    (cert := [(2, true, 4), (3, true, 4), (4, true, 2), (6, true, 4), (7, true, 4), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 4), (16, true, 4), (17, true, 4), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 2), (32, true, 2), (34, true, 4), (35, true, 4), (38, true, 2), (39, true, 2), (40, true, 4), (49, true, 4), (56, true, 2), (57, true, 1), (59, true, 4), (60, true, 4), (69, true, 4), (70, false, 4)])
    (bcert := [(166, false, 2), (244, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
