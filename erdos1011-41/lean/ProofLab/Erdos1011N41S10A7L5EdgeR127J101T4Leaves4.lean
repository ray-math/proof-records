import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse4)
    (cert := [(0, true, 4), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 6), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 25), (20, true, 1), (34, true, 2), (36, true, 2), (38, true, 1), (39, true, 1), (42, true, 4), (46, true, 3), (50, true, 29), (52, true, 2), (53, true, 25), (54, true, 2), (56, true, 2), (57, true, 3), (58, true, 4), (60, true, 4), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 2), (68, true, 2), (72, true, 4), (75, true, 1), (77, true, 2), (78, true, 3), (79, true, 1), (80, true, 1), (81, true, 3), (82, true, 1), (86, true, 6), (87, true, 4), (90, true, 4), (93, true, 4), (94, true, 4), (96, true, 8), (100, true, 2), (101, true, 3), (102, true, 3), (103, true, 3), (109, false, 1), (110, true, 7), (112, false, 25), (114, false, 3), (115, true, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse4)
    (cert := [(0, true, 64), (1, true, 58), (3, true, 64), (6, true, 58), (7, true, 348), (9, true, 6), (11, true, 64), (12, true, 64), (13, true, 64), (14, true, 354), (15, true, 64), (16, true, 64), (17, true, 64), (18, true, 64), (19, true, 64), (20, true, 64), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 2), (28, true, 4), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 29), (35, true, 29), (37, true, 6), (38, true, 29), (40, true, 6), (41, true, 6), (43, true, 58), (44, true, 6), (45, true, 6), (47, true, 354), (48, true, 308), (49, true, 290), (51, true, 6), (52, true, 29), (54, true, 29), (55, true, 6), (56, true, 29), (57, true, 58), (58, true, 58), (59, true, 6), (60, true, 58), (61, true, 6), (62, true, 29), (65, true, 29), (67, true, 6), (69, true, 29), (70, true, 6), (71, true, 6), (73, true, 58), (74, true, 6), (76, true, 29), (77, true, 58), (80, true, 29), (81, true, 58), (83, true, 6), (84, true, 6), (85, true, 64), (86, true, 17), (88, true, 58), (89, true, 6), (91, true, 58), (92, true, 6), (93, true, 58), (95, true, 58), (97, true, 116), (98, true, 2), (99, true, 4), (100, true, 29), (102, true, 58), (103, true, 348), (104, true, 58), (105, true, 58), (106, true, 6), (107, false, 6), (108, false, 6), (110, true, 116), (111, false, 6), (113, false, 290), (114, true, 662)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
