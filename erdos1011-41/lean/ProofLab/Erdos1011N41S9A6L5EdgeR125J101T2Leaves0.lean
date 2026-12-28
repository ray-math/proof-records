import ProofLab.Erdos1011N41S9A6L5EdgeR125J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse0)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 2), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 3), (14, true, 1), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 32), (20, true, 1), (21, true, 2), (22, true, 3), (23, true, 6), (26, true, 1), (27, true, 2), (28, true, 4), (29, true, 1), (30, true, 4), (31, true, 2), (32, true, 1), (34, true, 4), (35, true, 3), (36, true, 2), (38, true, 6), (40, true, 6), (42, true, 6), (43, true, 2), (44, true, 4), (45, true, 2), (46, true, 4), (48, true, 12), (50, true, 3), (51, true, 2), (52, true, 4), (53, true, 4), (54, true, 4), (58, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 8), (13, true, 2), (15, true, 2), (16, true, 2), (19, true, 12), (20, true, 2), (22, true, 2), (24, true, 2), (25, true, 10), (27, true, 2), (28, true, 2), (30, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (39, true, 2), (41, true, 2), (44, true, 2), (45, true, 2), (47, true, 4), (49, true, 1), (52, true, 2), (53, true, 2), (54, true, 2), (57, false, 10), (58, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
