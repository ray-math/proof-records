import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 2), (2, true, 1), (3, true, 2), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 6), (12, true, 3), (13, true, 3), (14, true, 2), (15, true, 3), (16, true, 2), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 1), (22, true, 1), (24, true, 1), (25, true, 4), (26, true, 4), (27, true, 18), (32, true, 6), (33, true, 5), (34, true, 1), (35, true, 4), (37, true, 8), (38, true, 7), (39, true, 9), (41, true, 1), (42, true, 5), (44, true, 12), (46, true, 8), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 4), (59, true, 2), (60, true, 1), (61, true, 1), (62, true, 2), (64, false, 1), (66, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (7, true, 14), (8, true, 14), (9, true, 28), (10, true, 14), (12, true, 28), (13, true, 28), (14, true, 28), (15, true, 28), (16, true, 14), (17, true, 14), (18, true, 7), (19, true, 7), (20, true, 7), (23, true, 6), (24, true, 14), (25, true, 7), (26, true, 7), (28, true, 28), (29, true, 14), (30, true, 14), (31, true, 6), (33, true, 21), (35, true, 7), (36, true, 14), (40, true, 7), (42, true, 7), (43, true, 21), (45, true, 14), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (56, true, 14), (57, true, 6), (58, true, 1), (60, true, 14), (61, true, 14), (62, true, 14), (64, false, 14), (65, false, 14), (66, true, 21), (68, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
