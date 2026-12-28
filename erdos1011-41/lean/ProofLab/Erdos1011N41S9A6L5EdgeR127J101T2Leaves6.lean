import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse6)
    (cert := [(0, true, 3), (3, true, 13), (4, true, 2), (5, true, 1), (6, true, 12), (8, true, 2), (9, true, 13), (10, true, 13), (11, true, 13), (12, true, 13), (13, true, 13), (14, true, 13), (15, true, 1), (16, true, 10), (17, true, 1), (18, true, 10), (19, true, 1), (20, true, 10), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 10), (26, true, 1), (27, true, 10), (28, true, 1), (29, true, 10), (30, true, 2), (32, true, 1), (33, true, 10), (34, true, 25), (35, true, 1), (37, true, 1), (38, true, 13), (40, true, 140), (41, true, 11), (42, true, 144), (43, true, 142), (44, true, 2), (45, true, 1), (46, true, 10), (47, true, 1), (48, true, 10), (49, true, 2), (50, true, 1), (51, true, 10), (53, true, 3), (54, true, 1), (55, true, 2), (57, true, 1), (59, true, 1), (60, true, 1), (61, true, 2), (62, true, 1), (63, true, 12), (64, true, 2), (66, true, 1), (67, true, 10), (68, true, 2), (70, true, 1), (71, true, 9), (72, true, 1), (73, true, 2), (74, true, 2), (76, true, 4), (78, true, 2), (80, true, 10), (82, true, 1), (83, true, 1), (84, true, 12), (85, true, 12), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 1), (90, true, 10), (91, true, 151), (92, true, 25), (93, false, 152), (94, false, 14), (95, true, 2), (96, true, 143)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse6)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 1), (3, true, 1), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (21, true, 1), (22, true, 1), (24, true, 1), (31, true, 2), (34, true, 2), (35, true, 1), (36, true, 11), (37, true, 1), (39, true, 2), (42, true, 1), (43, true, 1), (49, true, 2), (52, true, 1), (53, true, 2), (54, true, 1), (56, true, 2), (58, true, 1), (60, true, 1), (61, true, 1), (62, true, 2), (63, true, 2), (65, true, 2), (69, true, 2), (73, true, 2), (75, true, 2), (77, true, 4), (79, true, 1), (81, true, 1), (83, true, 1), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (92, true, 2), (93, false, 1), (94, true, 2), (95, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
