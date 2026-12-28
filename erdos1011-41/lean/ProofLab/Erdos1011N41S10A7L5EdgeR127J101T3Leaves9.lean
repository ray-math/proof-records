import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse9)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (31, true, 1), (32, true, 1), (33, true, 1), (37, true, 2), (43, true, 1), (44, true, 1), (45, true, 1), (49, true, 2), (51, true, 1), (52, true, 1), (53, true, 1), (57, true, 2), (59, true, 1), (60, true, 2), (61, true, 1), (62, true, 2), (63, true, 1), (64, true, 2), (66, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (75, true, 1), (79, true, 2), (80, true, 2), (81, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse9)
    (cert := [(0, true, 62), (3, true, 68), (5, true, 68), (6, true, 62), (7, true, 62), (8, true, 68), (9, true, 68), (10, true, 68), (11, true, 68), (12, true, 68), (13, true, 68), (14, true, 68), (15, true, 68), (16, true, 68), (17, true, 68), (18, true, 6), (19, true, 2), (20, true, 4), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 2), (30, true, 4), (31, true, 31), (32, true, 31), (33, true, 31), (34, true, 6), (35, true, 6), (36, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 31), (44, true, 31), (45, true, 31), (46, true, 6), (47, true, 6), (48, true, 6), (50, true, 6), (51, true, 31), (52, true, 31), (53, true, 31), (54, true, 6), (55, true, 6), (56, true, 6), (58, true, 6), (59, true, 31), (60, true, 62), (61, true, 31), (62, true, 62), (63, true, 31), (64, true, 62), (65, true, 6), (67, true, 6), (69, true, 6), (73, true, 62), (74, true, 6), (76, true, 31), (77, true, 68), (78, true, 68), (79, true, 62), (80, true, 62), (81, true, 62), (82, true, 6), (83, true, 62), (84, true, 68), (85, true, 68), (86, true, 68), (87, true, 62), (88, true, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse9_subset r hr


end ProofLab.Erdos1011N41
