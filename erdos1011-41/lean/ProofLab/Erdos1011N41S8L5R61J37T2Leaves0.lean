import ProofLab.Erdos1011N41S8L5R61J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse0)
    (cert := [(2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 6), (7, true, 8), (9, true, 8), (10, true, 6), (11, true, 8), (12, true, 6), (13, true, 8), (14, true, 6), (17, true, 2), (18, true, 98), (21, true, 14), (24, true, 14), (28, true, 2), (32, true, 2), (34, true, 2), (35, true, 8), (36, true, 4), (38, true, 28), (41, true, 2), (42, true, 8), (43, true, 4), (44, true, 28), (48, true, 2), (50, true, 2), (53, true, 2), (54, true, 6), (55, true, 8), (57, true, 2), (62, true, 2), (63, true, 5), (64, true, 8), (65, true, 8), (66, true, 8), (78, false, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse0)
    (cert := [(0, true, 8), (1, true, 3), (4, true, 5), (7, true, 3), (8, true, 2), (9, true, 3), (10, true, 3), (11, true, 6), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (19, true, 8), (20, true, 44), (22, true, 6), (23, true, 46), (25, true, 6), (26, true, 5), (27, true, 6), (29, true, 5), (30, true, 5), (31, true, 5), (33, true, 6), (34, true, 6), (37, true, 2), (39, true, 2), (40, true, 8), (42, true, 6), (45, true, 12), (46, true, 5), (47, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 6), (56, true, 12), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 3), (64, true, 8), (65, true, 8), (66, true, 3), (67, true, 5), (68, true, 5), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 8), (79, false, 44), (80, false, 46)])
    (bcert := [(1126, false, 5), (1134, false, 5), (1142, false, 5), (1158, false, 5), (1166, false, 5), (1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 5), (1196, false, 5), (1197, false, 5), (1198, false, 5), (1204, false, 5), (1206, false, 5), (1220, false, 5), (1221, false, 5), (1222, false, 5), (1224, false, 5), (1225, false, 5), (1228, false, 5), (1229, false, 5), (1230, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
