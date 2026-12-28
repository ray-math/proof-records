import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse2)
    (cert := [(0, true, 96), (1, true, 87), (2, true, 96), (5, true, 87), (6, true, 87), (8, true, 9), (9, true, 87), (10, true, 96), (11, true, 96), (12, true, 96), (13, true, 96), (14, true, 96), (15, true, 96), (16, true, 1227), (17, true, 96), (18, true, 36), (19, true, 96), (21, true, 9), (22, true, 9), (23, true, 9), (25, true, 9), (26, true, 9), (28, true, 9), (29, true, 9), (30, true, 9), (31, true, 9), (32, true, 9), (33, true, 3), (34, true, 6), (35, true, 29), (37, true, 29), (38, true, 9), (39, true, 29), (40, true, 6), (41, true, 3), (43, true, 9), (44, true, 87), (45, true, 87), (47, true, 9), (48, true, 9), (49, true, 87), (50, true, 96), (51, true, 1131), (54, true, 9), (56, true, 29), (57, true, 29), (58, true, 9), (59, true, 29), (61, true, 9), (63, true, 174), (64, true, 9), (65, true, 29), (66, true, 29), (67, true, 9), (68, true, 29), (70, true, 9), (71, true, 9), (73, true, 174), (75, true, 9), (76, true, 87), (77, true, 58), (78, true, 58), (79, true, 87), (80, true, 29), (81, true, 58), (82, true, 29), (83, true, 9), (84, true, 67), (85, true, 38), (86, true, 96), (87, true, 2), (89, true, 174), (90, true, 9), (92, true, 174), (93, true, 9), (95, true, 174), (96, true, 87), (97, true, 87), (99, true, 348), (100, true, 9), (101, true, 29), (102, true, 58), (104, true, 1218), (105, true, 87), (106, true, 87), (107, true, 87), (108, true, 9), (109, false, 9), (110, false, 9), (113, false, 9), (114, true, 183), (115, false, 1131)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse2)
    (cert := [(0, true, 16), (1, true, 8), (2, true, 16), (3, true, 7), (4, true, 7), (5, true, 8), (6, true, 15), (7, true, 9), (8, true, 8), (9, true, 1), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 100), (15, true, 16), (16, true, 100), (17, true, 16), (18, true, 94), (19, true, 16), (20, true, 1), (22, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (34, true, 1), (35, true, 8), (36, true, 1), (37, true, 7), (38, true, 1), (39, true, 8), (40, true, 1), (42, true, 1), (44, true, 3), (46, true, 13), (47, true, 1), (48, true, 1), (49, true, 15), (52, true, 99), (53, true, 1), (55, true, 5), (56, true, 3), (57, true, 8), (58, true, 1), (59, true, 8), (60, true, 84), (61, true, 1), (62, true, 16), (64, true, 1), (65, true, 8), (66, true, 8), (67, true, 1), (68, true, 8), (69, true, 1), (71, true, 1), (72, true, 15), (74, true, 1), (75, true, 1), (76, true, 10), (77, true, 7), (78, true, 7), (79, true, 14), (81, true, 7), (82, true, 3), (83, true, 1), (84, true, 8), (86, true, 16), (88, true, 16), (90, true, 1), (91, true, 16), (93, true, 1), (94, true, 16), (96, true, 2), (97, true, 14), (98, true, 32), (100, true, 1), (101, true, 8), (103, true, 7), (104, true, 99), (105, true, 15), (106, true, 8), (107, true, 15), (108, true, 1), (109, false, 1), (110, false, 1), (112, false, 84), (113, false, 1), (114, true, 15), (115, true, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
