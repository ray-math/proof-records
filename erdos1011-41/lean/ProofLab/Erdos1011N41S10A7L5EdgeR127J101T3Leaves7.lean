import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse7)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 5), (18, true, 1), (21, true, 1), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 1), (27, true, 1), (29, true, 1), (31, true, 1), (32, true, 7), (34, true, 1), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 1), (40, true, 1), (42, true, 1), (44, true, 1), (45, true, 7), (48, true, 3), (49, true, 3), (50, true, 3), (52, true, 1), (54, true, 1), (56, true, 1), (57, true, 1), (59, true, 4), (60, true, 3), (61, true, 3), (62, true, 6), (63, true, 1), (65, true, 3), (66, true, 6), (67, true, 6), (68, true, 3), (69, true, 1), (71, true, 1), (72, true, 7), (74, true, 1), (76, true, 1), (77, true, 7), (79, true, 1), (80, true, 7), (82, true, 6), (83, true, 1), (84, true, 13), (86, true, 1), (87, true, 2), (88, true, 6), (89, true, 6), (90, true, 6), (91, false, 52), (92, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse7)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 5), (19, true, 1), (20, true, 1), (22, true, 3), (23, true, 3), (24, true, 3), (26, true, 1), (28, true, 1), (30, true, 1), (31, true, 1), (33, true, 7), (34, true, 1), (35, true, 3), (36, true, 3), (37, true, 3), (39, true, 1), (41, true, 1), (43, true, 1), (44, true, 1), (46, true, 5), (47, true, 2), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 1), (53, true, 1), (55, true, 1), (57, true, 1), (58, true, 7), (61, true, 3), (62, true, 6), (64, true, 1), (65, true, 3), (66, true, 6), (67, true, 6), (68, true, 3), (70, true, 1), (71, true, 1), (73, true, 7), (75, true, 1), (76, true, 1), (78, true, 7), (79, true, 1), (81, true, 7), (82, true, 4), (83, true, 3), (85, true, 13), (86, true, 1), (87, true, 2), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (92, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse7_subset r hr


end ProofLab.Erdos1011N41
