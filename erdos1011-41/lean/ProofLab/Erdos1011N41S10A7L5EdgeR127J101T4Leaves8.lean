import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse8)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 3), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 3), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 3), (36, true, 8), (37, true, 4), (38, true, 4), (39, true, 8), (40, true, 8), (41, true, 4), (42, true, 2), (43, true, 1), (45, true, 3), (47, true, 3), (48, true, 3), (50, true, 8), (51, true, 1), (52, true, 2), (54, true, 3), (55, true, 1), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 8), (61, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse8)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 10), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 2), (20, true, 8), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 1), (25, true, 1), (26, true, 1), (31, true, 2), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 2), (36, true, 2), (37, true, 1), (38, true, 1), (39, true, 2), (40, true, 2), (41, true, 1), (44, true, 2), (45, true, 2), (46, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 1), (56, true, 2), (57, true, 2), (58, true, 10), (59, true, 2), (60, true, 6), (61, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
