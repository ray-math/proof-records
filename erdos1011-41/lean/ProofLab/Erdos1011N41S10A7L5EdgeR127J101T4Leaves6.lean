import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse6)
    (cert := [(0, true, 434), (2, true, 62), (3, true, 68), (5, true, 68), (8, true, 62), (9, true, 62), (10, true, 68), (11, true, 68), (12, true, 68), (13, true, 68), (14, true, 68), (15, true, 68), (16, true, 68), (17, true, 68), (18, true, 68), (19, true, 440), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (32, true, 31), (34, true, 31), (36, true, 31), (37, true, 6), (38, true, 6), (39, true, 6), (41, true, 62), (42, true, 6), (43, true, 6), (47, true, 4), (48, true, 2), (49, true, 6), (50, true, 4), (51, true, 2), (52, true, 31), (54, true, 62), (55, true, 372), (57, true, 31), (58, true, 31), (60, true, 6), (62, true, 6), (63, true, 68), (64, true, 440), (65, true, 6), (66, true, 62), (67, true, 6), (68, true, 378), (69, true, 31), (70, true, 372), (71, true, 31), (72, true, 31), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 62), (79, true, 6), (80, true, 31), (81, true, 31), (82, true, 31), (83, true, 62), (84, true, 31), (85, true, 31), (87, true, 62), (88, true, 6), (89, true, 62), (91, true, 6), (93, true, 62), (94, true, 6), (95, true, 62), (96, true, 62), (99, true, 124), (101, true, 6), (102, true, 31), (105, true, 68), (106, true, 68), (107, true, 62), (108, true, 62), (110, true, 6), (113, false, 372), (114, true, 508), (116, true, 434), (117, true, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse6)
    (cert := [(0, true, 16), (1, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 8), (9, true, 16), (10, true, 16), (11, true, 56), (12, true, 16), (13, true, 56), (14, true, 16), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 56), (19, true, 16), (31, true, 8), (33, true, 8), (35, true, 8), (40, true, 3), (44, true, 56), (45, true, 56), (46, true, 56), (53, true, 8), (56, true, 8), (59, true, 8), (61, true, 40), (63, true, 56), (64, true, 56), (66, true, 3), (69, true, 8), (71, true, 8), (73, true, 8), (78, true, 3), (80, true, 8), (81, true, 16), (83, true, 24), (85, true, 8), (86, true, 16), (90, true, 3), (92, true, 3), (95, true, 3), (97, true, 3), (98, true, 7), (99, true, 8), (100, true, 4), (103, true, 3), (104, true, 5), (105, true, 56), (107, true, 16), (108, true, 16), (109, true, 16), (112, false, 40), (114, true, 112), (115, true, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
