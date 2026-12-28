import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse7)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 2), (3, true, 4), (4, true, 2), (5, true, 6), (6, true, 6), (7, true, 4), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 36), (17, true, 2), (18, true, 2), (19, true, 2), (23, true, 6), (25, true, 34), (26, true, 2), (28, true, 2), (29, true, 6), (32, true, 2), (35, true, 2), (36, true, 4), (38, true, 30), (40, true, 4), (41, true, 4), (43, true, 4), (44, true, 4), (46, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (52, true, 6), (54, true, 6), (56, true, 6), (57, true, 4), (58, true, 2), (59, true, 12), (61, true, 2), (63, true, 2), (64, true, 2), (66, true, 1), (68, true, 6), (69, true, 6), (70, true, 2), (71, true, 6), (74, true, 34), (76, true, 6), (78, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse7)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 3), (6, true, 2), (7, true, 2), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 1), (26, true, 1), (27, true, 2), (28, true, 1), (29, true, 2), (30, true, 3), (31, true, 10), (33, true, 1), (34, true, 1), (37, true, 1), (39, true, 3), (40, true, 1), (41, true, 1), (42, true, 1), (44, true, 1), (45, true, 2), (46, true, 1), (47, true, 1), (49, true, 3), (51, true, 3), (53, true, 1), (55, true, 1), (60, true, 2), (62, true, 1), (65, true, 1), (67, true, 3), (68, true, 3), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 1), (75, false, 1), (76, true, 5), (77, true, 2), (78, true, 3), (79, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
