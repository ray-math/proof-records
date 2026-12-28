import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse5)
    (cert := [(0, true, 84), (1, true, 70), (3, true, 14), (4, true, 70), (6, true, 70), (9, true, 84), (10, true, 84), (11, true, 84), (12, true, 84), (13, true, 84), (14, true, 7), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 35), (19, true, 35), (20, true, 14), (21, true, 35), (22, true, 14), (23, true, 14), (24, true, 10), (27, true, 14), (28, true, 70), (29, true, 84), (30, true, 84), (32, true, 70), (33, true, 35), (34, true, 35), (35, true, 14), (36, true, 35), (37, true, 14), (38, true, 14), (40, true, 10), (41, true, 14), (42, true, 35), (43, true, 35), (44, true, 35), (45, true, 35), (46, true, 35), (47, true, 35), (48, true, 14), (49, true, 70), (50, true, 49), (51, true, 49), (52, true, 7), (53, true, 70), (55, true, 10), (56, true, 14), (58, true, 10), (59, true, 14), (60, true, 10), (63, true, 10), (64, true, 50), (66, true, 30), (67, true, 14), (68, true, 10), (69, true, 25), (71, true, 70), (73, true, 70), (74, true, 70), (75, true, 14), (78, true, 70), (79, true, 238)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse5)
    (cert := [(2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (31, true, 11), (39, true, 2), (42, true, 1), (43, true, 1), (45, true, 1), (46, true, 1), (50, true, 1), (51, true, 1), (54, true, 2), (57, true, 2), (61, true, 2), (62, true, 1), (63, true, 1), (65, true, 4), (70, true, 1), (71, true, 1), (72, true, 1), (74, true, 1), (76, true, 1), (77, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
