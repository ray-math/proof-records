import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 5), (1, true, 10), (3, true, 5), (4, true, 21), (5, true, 5), (6, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 1), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 3), (18, true, 3), (20, true, 3), (22, true, 5), (23, true, 1), (24, true, 49), (27, true, 3), (28, true, 3), (29, true, 16), (30, true, 3), (32, true, 6), (34, true, 1), (35, true, 8), (36, true, 9), (38, true, 2), (39, true, 4), (41, true, 2), (42, true, 2), (43, true, 5), (44, true, 5), (45, true, 1), (48, true, 6), (49, true, 6), (52, true, 6), (53, true, 4), (54, true, 2), (56, true, 12), (59, true, 3), (61, true, 3), (64, true, 3), (65, true, 5), (66, true, 5), (67, true, 5), (68, false, 16), (69, false, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 14), (2, true, 12), (4, true, 28), (5, true, 14), (6, true, 14), (7, true, 12), (8, true, 14), (9, true, 14), (10, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 2), (25, true, 14), (26, true, 68), (28, true, 14), (29, true, 28), (30, true, 14), (31, true, 14), (33, true, 2), (35, true, 28), (36, true, 28), (37, true, 28), (40, true, 7), (41, true, 7), (42, true, 7), (43, true, 21), (46, true, 28), (47, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 8), (57, true, 8), (58, true, 2), (60, true, 2), (62, true, 2), (63, true, 5), (65, true, 14), (66, true, 14), (67, true, 2), (68, false, 42), (69, true, 14), (70, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
