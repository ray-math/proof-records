import ProofLab.Erdos1011N41S8L5R237J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse0)
    (cert := [(0, true, 25), (1, true, 6), (2, true, 13), (3, true, 6), (5, true, 12), (6, true, 13), (7, true, 39), (8, true, 13), (9, true, 39), (10, true, 1), (11, true, 7), (12, true, 14), (14, true, 1), (15, true, 13), (16, true, 1), (17, true, 13), (18, true, 7), (20, true, 7), (21, true, 17), (22, true, 4), (24, true, 112), (28, true, 7), (31, true, 33), (33, true, 7), (35, true, 7), (36, true, 33), (37, true, 7), (38, true, 21), (42, true, 59), (45, true, 7), (48, true, 33), (49, true, 7), (54, true, 2), (55, true, 6), (56, true, 6), (63, true, 26), (65, true, 7), (68, true, 39), (69, true, 39), (70, true, 13), (72, true, 52), (73, true, 26), (74, true, 26), (75, true, 26), (76, true, 26), (77, true, 26), (78, true, 26), (79, false, 33), (81, false, 59), (83, false, 112)])
    (bcert := [(1126, false, 26), (1134, false, 26), (1140, false, 26), (1144, false, 26), (1158, false, 26), (1172, false, 26), (1176, false, 26), (1190, false, 26), (1198, false, 26), (1204, false, 26), (1254, false, 26), (1262, false, 26), (1268, false, 26), (1318, false, 26), (1326, false, 26), (1332, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse0)
    (cert := [(2, true, 12), (3, true, 22), (4, true, 4), (5, true, 24), (6, true, 12), (7, true, 36), (10, true, 14), (11, true, 14), (12, true, 36), (13, true, 12), (15, true, 36), (17, true, 36), (18, true, 14), (19, true, 12), (20, true, 14), (22, true, 34), (23, true, 18), (25, true, 60), (26, true, 24), (27, true, 12), (29, true, 12), (30, true, 12), (32, true, 12), (34, true, 36), (35, true, 14), (36, true, 160), (37, true, 14), (38, true, 24), (39, true, 18), (40, true, 10), (41, true, 12), (43, true, 12), (44, true, 12), (46, true, 24), (47, true, 12), (48, true, 12), (49, true, 24), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 12), (55, true, 4), (57, true, 24), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 12), (64, true, 12), (65, true, 12), (66, true, 2), (67, true, 5), (68, true, 24), (69, true, 24), (70, true, 24), (71, true, 12), (79, false, 160), (80, false, 36), (82, false, 24), (83, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
