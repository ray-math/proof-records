import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse14)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 46), (16, true, 2), (17, true, 22), (25, true, 2), (31, true, 2), (33, true, 1), (34, true, 1), (35, true, 1), (37, true, 2), (40, true, 2), (43, true, 2), (45, true, 2), (47, true, 4), (52, true, 2), (53, true, 1), (54, true, 22), (55, true, 44), (57, true, 2), (59, true, 20), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (74, true, 1), (75, true, 1), (76, true, 1), (78, true, 2), (80, true, 2), (82, true, 2), (83, true, 2), (84, true, 4), (86, true, 1), (87, true, 2), (88, true, 2), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 2), (95, true, 2), (97, true, 2), (98, true, 4), (100, true, 2), (102, true, 2), (103, true, 4), (105, true, 2), (106, true, 4), (109, true, 4), (110, true, 6), (111, true, 1), (113, true, 1), (114, true, 1), (117, true, 2), (119, true, 2), (120, true, 46), (127, true, 22), (128, true, 3), (129, false, 44), (130, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse14)
    (cert := [(0, true, 50), (3, true, 50), (4, true, 55), (6, true, 55), (8, true, 50), (9, true, 55), (10, true, 55), (11, true, 55), (12, true, 55), (13, true, 55), (14, true, 55), (15, true, 327), (16, true, 55), (17, true, 55), (18, true, 54), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (26, true, 1), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 1), (32, true, 5), (33, true, 25), (34, true, 25), (35, true, 25), (36, true, 5), (38, true, 1), (39, true, 5), (41, true, 1), (42, true, 5), (44, true, 1), (46, true, 1), (48, true, 48), (49, true, 3), (50, true, 5), (51, true, 5), (52, true, 50), (53, true, 50), (55, true, 272), (56, true, 5), (57, true, 1), (58, true, 5), (60, true, 54), (61, true, 55), (62, true, 25), (63, true, 25), (64, true, 25), (65, true, 5), (66, true, 1), (67, true, 5), (68, true, 1), (69, true, 5), (70, true, 1), (71, true, 1), (72, true, 51), (73, true, 5), (74, true, 25), (75, true, 25), (76, true, 25), (77, true, 5), (78, true, 1), (79, true, 5), (80, true, 1), (81, true, 5), (82, true, 1), (83, true, 1), (84, true, 51), (85, true, 5), (86, true, 25), (87, true, 50), (88, true, 1), (89, true, 25), (90, true, 25), (91, true, 25), (92, true, 25), (93, true, 50), (94, true, 5), (96, true, 1), (97, true, 1), (98, true, 51), (99, true, 5), (101, true, 1), (102, true, 1), (103, true, 51), (104, true, 5), (105, true, 1), (107, true, 51), (108, true, 44), (109, true, 7), (110, true, 101), (112, true, 5), (115, true, 1), (116, true, 24), (117, true, 55), (118, true, 55), (119, true, 50), (120, true, 322), (121, true, 5), (126, false, 5), (128, true, 100), (129, false, 272), (130, true, 109)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse14_subset r hr


end ProofLab.Erdos1011N41
