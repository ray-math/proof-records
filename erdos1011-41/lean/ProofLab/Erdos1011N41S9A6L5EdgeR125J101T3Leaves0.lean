import ProofLab.Erdos1011N41S9A6L5EdgeR125J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t3_sparse0)
    (cert := [(0, true, 16), (1, true, 16), (3, true, 8), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 8), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 10), (14, true, 4), (15, true, 6), (16, true, 16), (17, true, 8), (18, true, 128), (20, true, 10), (21, true, 10), (22, true, 24), (24, true, 10), (25, true, 16), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 10), (30, true, 12), (31, true, 16), (32, true, 6), (33, true, 24), (36, true, 24), (38, true, 24), (39, true, 16), (40, true, 8), (41, true, 8), (42, true, 16), (44, true, 48), (47, true, 5), (50, true, 7), (51, true, 16), (52, true, 16), (53, true, 16), (54, true, 8), (55, true, 16), (58, false, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t3_sparse0)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 60), (3, true, 84), (4, true, 84), (5, true, 84), (6, true, 84), (8, true, 84), (9, true, 84), (10, true, 84), (11, true, 84), (12, true, 84), (13, true, 63), (14, true, 42), (15, true, 21), (17, true, 24), (19, true, 84), (20, true, 63), (21, true, 63), (23, true, 24), (24, true, 63), (25, true, 84), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 63), (30, true, 42), (31, true, 84), (32, true, 21), (34, true, 24), (35, true, 24), (37, true, 24), (39, true, 24), (41, true, 24), (43, true, 36), (45, true, 36), (46, true, 36), (48, true, 22), (49, true, 19), (50, true, 1), (51, true, 84), (52, true, 84), (53, true, 24), (55, true, 84), (58, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
