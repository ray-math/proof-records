import ProofLab.Erdos1011N41S8L5R237J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse1)
    (cert := [(0, true, 86), (2, true, 61), (3, true, 4), (4, true, 32), (5, true, 33), (7, true, 62), (8, true, 58), (9, true, 62), (10, true, 30), (12, true, 29), (13, true, 29), (14, true, 4), (15, true, 26), (17, true, 3), (18, true, 29), (19, true, 29), (20, true, 4), (21, true, 18), (22, true, 10), (23, true, 29), (24, true, 30), (26, true, 57), (27, true, 4), (29, true, 58), (30, true, 61), (31, true, 58), (32, true, 4), (34, true, 28), (35, true, 32), (38, true, 173), (39, true, 29), (40, true, 8), (41, true, 4), (42, true, 28), (43, true, 29), (44, true, 30), (45, true, 57), (47, true, 4), (48, true, 2), (50, true, 2), (52, true, 28), (53, true, 32), (56, true, 4), (57, true, 28), (58, true, 58), (59, true, 4), (60, true, 4), (63, true, 28), (64, true, 32), (66, true, 29), (67, true, 57), (68, true, 90), (69, true, 58), (70, true, 4), (71, true, 28), (72, true, 28), (73, true, 28), (74, false, 8), (75, false, 173), (77, true, 177)])
    (bcert := [(1126, false, 28), (1134, false, 28), (1158, false, 28), (1190, false, 28), (1198, false, 28), (1222, false, 28), (1254, false, 28), (1262, false, 28), (1286, false, 28), (1318, false, 28), (1326, false, 28), (1350, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 2 ++ [⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t2_sparse1)
    (cert := [(0, true, 51), (1, true, 6), (3, true, 9), (4, true, 14), (5, true, 29), (6, true, 37), (7, true, 52), (8, true, 43), (9, true, 52), (10, true, 19), (11, true, 3), (12, true, 23), (13, true, 33), (14, true, 9), (16, true, 33), (18, true, 33), (19, true, 23), (20, true, 9), (21, true, 8), (23, true, 23), (24, true, 10), (25, true, 31), (26, true, 28), (27, true, 5), (28, true, 4), (33, true, 19), (34, true, 8), (35, true, 17), (36, true, 10), (37, true, 10), (38, true, 48), (39, true, 23), (40, true, 93), (41, true, 9), (42, true, 8), (43, true, 23), (44, true, 41), (45, true, 28), (46, true, 43), (47, true, 9), (49, true, 19), (51, true, 8), (53, true, 17), (54, true, 10), (55, true, 10), (56, true, 9), (57, true, 8), (58, true, 46), (59, true, 9), (61, true, 9), (62, true, 8), (64, true, 17), (65, true, 10), (66, true, 13), (67, true, 18), (68, true, 60), (69, true, 43), (70, true, 9), (71, true, 8), (72, true, 8), (73, true, 8), (74, false, 93), (75, false, 48), (76, true, 43)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1158, false, 8), (1190, false, 8), (1198, false, 8), (1222, false, 8), (1254, false, 8), (1262, false, 8), (1286, false, 8), (1318, false, 8), (1326, false, 8), (1350, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
