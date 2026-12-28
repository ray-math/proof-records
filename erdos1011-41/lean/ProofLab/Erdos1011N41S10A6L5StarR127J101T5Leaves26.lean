import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse26)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (4, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (18, true, 3), (19, true, 2), (20, true, 2), (21, true, 3), (23, true, 4), (25, true, 4), (27, true, 4), (30, true, 5), (31, true, 5), (33, true, 4), (34, true, 1), (36, true, 5), (37, true, 4), (38, true, 3), (40, true, 6), (41, true, 103), (42, true, 69), (46, true, 111), (47, true, 77), (50, true, 5), (52, true, 4), (54, true, 4), (56, true, 4), (59, true, 5), (60, true, 5), (62, true, 5), (65, true, 5), (67, true, 13), (68, true, 4), (72, true, 4), (73, true, 4), (75, true, 5), (77, true, 5), (80, true, 5), (82, true, 5), (84, true, 13), (86, true, 4), (89, true, 4), (90, true, 4), (91, true, 5), (93, true, 8), (95, true, 4), (98, true, 4), (99, true, 8), (103, true, 5), (105, true, 5), (107, true, 13), (109, true, 5), (110, true, 5), (112, true, 13), (115, true, 5), (118, true, 13), (121, true, 13), (124, true, 1), (125, true, 3), (126, true, 77), (127, true, 111), (129, true, 8), (130, false, 103), (135, false, 69), (137, true, 188)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse26)
    (cert := [(0, true, 130), (2, true, 130), (3, true, 130), (5, true, 130), (9, true, 130), (10, true, 130), (11, true, 1170), (12, true, 130), (13, true, 130), (15, true, 130), (17, true, 10), (20, true, 10), (22, true, 26), (24, true, 234), (25, true, 130), (26, true, 130), (27, true, 130), (28, true, 130), (29, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (38, true, 50), (39, true, 130), (40, true, 90), (43, true, 130), (44, true, 3530), (45, true, 1320), (48, true, 1040), (49, true, 1040), (51, true, 10), (52, true, 208), (53, true, 52), (55, true, 260), (57, true, 260), (58, true, 10), (61, true, 10), (63, true, 10), (64, true, 10), (66, true, 270), (69, true, 26), (70, true, 234), (71, true, 260), (74, true, 260), (76, true, 10), (78, true, 10), (79, true, 10), (81, true, 10), (83, true, 270), (85, true, 104), (87, true, 234), (88, true, 156), (89, true, 234), (92, true, 10), (94, true, 520), (96, true, 130), (97, true, 130), (99, true, 520), (100, true, 130), (101, true, 130), (102, true, 10), (104, true, 10), (106, true, 270), (108, true, 10), (111, true, 10), (113, true, 270), (114, true, 10), (116, true, 120), (117, true, 60), (119, true, 90), (120, true, 270), (122, true, 5), (123, true, 125), (127, true, 130), (128, true, 1450), (129, true, 130), (135, true, 3660), (136, false, 1040), (139, false, 1040), (140, false, 1320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse26_subset r hr


end ProofLab.Erdos1011N41
