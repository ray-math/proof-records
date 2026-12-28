import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T5Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse4)
    (cert := [(1, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 2), (19, true, 42), (44, true, 2), (45, true, 2), (47, true, 2), (53, true, 6), (61, true, 4), (64, true, 42), (70, true, 38), (73, true, 2), (74, true, 2), (77, true, 2), (83, true, 6), (87, true, 2), (88, true, 2), (90, true, 2), (96, true, 4), (97, true, 2), (100, true, 2), (101, true, 4), (102, true, 2), (103, true, 2), (104, true, 4), (105, true, 2), (107, true, 2), (108, true, 4), (109, true, 2), (111, true, 6), (115, true, 6), (119, true, 6), (121, true, 4), (122, true, 2), (123, true, 12), (129, true, 2), (132, true, 1), (133, true, 4), (136, true, 4), (137, true, 4), (142, true, 4), (143, true, 42), (144, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse4)
    (cert := [(0, true, 4292), (3, true, 4540), (6, true, 2108), (7, true, 4216), (9, true, 2184), (11, true, 4540), (12, true, 4540), (13, true, 4540), (14, true, 4540), (15, true, 4540), (16, true, 4540), (17, true, 4540), (18, true, 4540), (19, true, 4540), (20, true, 4540), (21, true, 324), (22, true, 248), (23, true, 324), (24, true, 248), (25, true, 324), (26, true, 248), (27, true, 324), (28, true, 248), (29, true, 324), (30, true, 248), (31, true, 324), (32, true, 248), (33, true, 324), (34, true, 248), (35, true, 324), (36, true, 248), (37, true, 324), (38, true, 248), (39, true, 324), (40, true, 124), (41, true, 124), (42, true, 324), (43, true, 248), (44, true, 1984), (45, true, 1984), (46, true, 324), (47, true, 1984), (48, true, 248), (49, true, 324), (50, true, 248), (51, true, 324), (52, true, 248), (54, true, 1023), (55, true, 244), (56, true, 80), (57, true, 248), (58, true, 324), (59, true, 248), (60, true, 248), (61, true, 3968), (62, true, 4292), (63, true, 972), (65, true, 160), (66, true, 164), (67, true, 248), (68, true, 324), (69, true, 248), (71, true, 4216), (72, true, 4216), (73, true, 1984), (74, true, 1984), (75, true, 324), (76, true, 648), (77, true, 1336), (78, true, 248), (79, true, 324), (80, true, 248), (81, true, 324), (82, true, 248), (84, true, 1023), (85, true, 324), (86, true, 248), (87, true, 1984), (88, true, 1984), (89, true, 324), (90, true, 1984), (91, true, 248), (92, true, 324), (93, true, 248), (94, true, 324), (95, true, 248), (96, true, 1023), (98, true, 324), (99, true, 248), (100, true, 1984), (101, true, 3968), (103, true, 1984), (104, true, 3968), (106, true, 324), (107, true, 1660), (108, true, 4292), (110, true, 248), (112, true, 1023), (113, true, 324), (114, true, 248), (116, true, 1023), (117, true, 324), (118, true, 248), (120, true, 1023), (121, true, 1023), (124, true, 124), (125, true, 899), (126, true, 3968), (127, true, 324), (128, true, 248), (130, true, 1023), (131, true, 961), (133, true, 4216), (134, true, 4216), (135, true, 3968), (136, true, 3968), (137, true, 3968), (138, true, 324), (139, true, 248), (140, false, 324), (142, true, 9232), (144, true, 8432)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
