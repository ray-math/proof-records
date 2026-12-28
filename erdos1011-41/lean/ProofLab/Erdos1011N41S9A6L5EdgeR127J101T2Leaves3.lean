import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse3)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 4), (19, true, 1), (20, true, 1), (21, true, 1), (25, true, 2), (27, true, 10), (28, true, 1), (30, true, 1), (31, true, 5), (33, true, 1), (35, true, 2), (37, true, 11), (42, true, 3), (45, true, 3), (48, true, 2), (49, true, 3), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 4), (60, true, 1), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 1), (68, true, 1), (69, true, 1), (72, true, 10), (76, false, 6), (78, true, 1), (79, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse3)
    (cert := [(1, true, 12), (2, true, 6), (4, true, 11), (5, true, 15), (6, true, 12), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 15), (12, true, 15), (14, true, 3), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 3), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 3), (23, true, 3), (24, true, 3), (26, true, 3), (28, true, 6), (29, true, 12), (30, true, 6), (31, true, 39), (32, true, 3), (33, true, 12), (34, true, 3), (36, true, 3), (38, true, 15), (39, true, 15), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 3), (45, true, 9), (46, true, 9), (47, true, 3), (49, true, 18), (50, true, 15), (52, true, 3), (54, true, 3), (59, true, 12), (61, true, 3), (64, true, 6), (65, true, 15), (66, true, 15), (67, true, 12), (68, true, 12), (69, true, 12), (70, true, 3), (73, false, 3), (76, false, 45), (77, true, 12), (78, true, 12), (79, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
