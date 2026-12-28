import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse5)
    (cert := [(0, true, 3), (3, true, 2), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 6), (15, true, 3), (16, true, 3), (17, true, 76), (18, true, 3), (19, true, 27), (20, true, 3), (22, true, 3), (23, true, 3), (25, true, 2), (27, true, 1), (28, true, 1), (30, true, 2), (32, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (38, true, 7), (39, true, 3), (40, true, 73), (43, true, 36), (44, true, 3), (48, true, 2), (49, true, 33), (50, true, 2), (52, true, 2), (53, true, 3), (55, true, 3), (58, true, 3), (59, true, 3), (61, true, 7), (64, true, 2), (65, true, 2), (67, true, 1), (68, true, 1), (69, true, 3), (71, true, 3), (74, true, 3), (75, true, 3), (77, true, 7), (79, true, 3), (80, true, 1), (81, true, 1), (83, true, 1), (84, true, 3), (86, true, 2), (88, true, 1), (89, true, 3), (90, true, 1), (91, true, 5), (93, true, 3), (94, true, 3), (96, true, 7), (99, true, 3), (100, true, 3), (102, true, 7), (105, true, 3), (107, true, 7), (108, true, 7), (110, true, 11), (112, true, 1), (113, true, 1), (115, true, 1), (116, true, 1), (117, true, 3), (118, true, 76), (119, true, 3), (121, true, 1), (123, false, 33), (125, false, 3), (127, false, 73), (128, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse5)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 3), (4, true, 1), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (12, true, 3), (13, true, 3), (14, true, 6), (15, true, 3), (16, true, 3), (17, true, 77), (19, true, 34), (20, true, 1), (21, true, 3), (24, true, 3), (26, true, 2), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 3), (33, true, 3), (35, true, 3), (36, true, 3), (37, true, 7), (39, true, 3), (41, true, 35), (42, true, 74), (45, true, 3), (46, true, 32), (47, true, 2), (50, true, 1), (51, true, 1), (52, true, 2), (54, true, 3), (56, true, 3), (57, true, 3), (60, true, 3), (62, true, 7), (63, true, 2), (66, true, 2), (67, true, 2), (70, true, 3), (72, true, 3), (73, true, 3), (76, true, 3), (78, true, 7), (79, true, 1), (80, true, 1), (81, true, 3), (82, true, 1), (85, true, 3), (86, true, 3), (87, true, 1), (88, true, 2), (91, true, 6), (92, true, 3), (95, true, 3), (97, true, 7), (98, true, 3), (101, true, 3), (103, true, 7), (104, true, 3), (106, true, 7), (109, true, 7), (111, true, 11), (112, true, 1), (114, true, 1), (115, true, 1), (116, true, 1), (117, true, 3), (119, true, 3), (120, true, 77), (121, true, 3), (125, false, 3), (127, true, 35), (130, false, 74), (132, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
