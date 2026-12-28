import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse264

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf528 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse264)
    (cert := [(0, true, 224), (1, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (9, true, 6), (10, true, 2), (11, true, 8), (12, true, 13), (15, true, 13), (16, true, 13), (17, true, 8), (19, true, 8), (22, true, 8), (24, true, 8), (25, true, 12), (26, true, 2), (28, true, 18), (29, true, 2), (30, true, 250), (31, true, 250), (32, true, 224), (33, true, 26), (39, true, 26), (40, true, 26), (41, true, 26), (42, true, 26), (43, true, 8), (44, true, 26), (45, true, 13), (48, true, 13), (49, true, 13), (51, true, 26), (52, true, 8), (54, true, 8), (56, true, 8), (58, true, 8), (59, true, 34), (62, true, 13), (64, true, 13), (65, true, 13), (66, true, 26), (67, true, 26), (68, true, 8), (69, true, 8), (70, true, 8), (72, true, 8), (73, true, 34), (74, true, 13), (75, true, 26), (77, true, 8), (79, true, 26), (80, true, 13), (83, true, 13), (84, true, 26), (85, true, 8), (87, true, 8), (88, true, 34), (90, true, 8), (92, true, 8), (93, true, 34), (95, true, 8), (96, true, 34), (97, true, 24), (98, true, 10), (100, true, 8), (101, true, 5), (102, true, 250), (103, true, 26), (104, true, 250), (106, true, 26), (107, true, 26), (108, true, 500), (109, true, 26), (110, false, 224), (113, true, 26), (114, true, 26), (115, true, 26), (117, true, 78), (120, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse264_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf529 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse264)
    (cert := [(0, true, 22), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 1), (14, true, 1), (16, true, 1), (18, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (27, true, 4), (30, true, 60), (31, true, 22), (32, true, 20), (33, true, 2), (34, true, 2), (35, true, 1), (36, true, 2), (37, true, 1), (38, true, 2), (43, true, 2), (44, true, 40), (45, true, 1), (46, true, 38), (47, true, 1), (50, true, 1), (51, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (60, true, 4), (61, true, 1), (63, true, 1), (65, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 4), (74, true, 2), (76, true, 1), (78, true, 2), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 2), (84, true, 1), (85, true, 2), (86, true, 2), (89, true, 4), (90, true, 2), (91, true, 2), (94, true, 4), (95, true, 2), (96, true, 4), (97, true, 4), (99, true, 1), (102, true, 22), (103, true, 2), (104, true, 22), (105, true, 2), (106, true, 2), (108, true, 82), (109, true, 4), (110, false, 20), (112, true, 1), (113, true, 40), (114, true, 2), (116, true, 5), (117, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse264_subset r hr


end ProofLab.Erdos1011N41
