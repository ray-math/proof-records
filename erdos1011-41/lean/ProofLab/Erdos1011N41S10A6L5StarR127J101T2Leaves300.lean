import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse300

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf600 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse300)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (17, true, 1), (19, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 4), (30, true, 2), (31, true, 62), (32, true, 2), (33, true, 38), (34, true, 2), (35, true, 2), (39, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 22), (48, true, 1), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 22), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 4), (62, true, 1), (63, true, 1), (65, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (72, true, 4), (74, true, 2), (75, true, 1), (76, true, 2), (77, true, 1), (78, true, 2), (81, true, 1), (82, true, 2), (86, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (91, true, 2), (92, true, 4), (94, true, 2), (95, true, 4), (97, true, 4), (101, true, 1), (102, true, 2), (103, true, 2), (104, true, 40), (105, true, 2), (108, true, 64), (109, false, 38), (112, true, 28), (114, true, 2), (116, true, 2), (117, true, 4), (118, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse300_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf601 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse300)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (15, true, 3), (16, true, 1), (17, true, 3), (18, true, 1), (20, true, 3), (21, true, 1), (26, true, 1), (28, true, 3), (29, true, 2), (32, true, 3), (33, true, 1), (35, true, 3), (36, true, 3), (37, true, 1), (38, true, 3), (40, true, 3), (41, true, 1), (43, true, 2), (46, true, 2), (47, true, 3), (48, true, 3), (49, true, 1), (50, true, 3), (51, true, 3), (54, true, 3), (55, true, 4), (59, true, 3), (60, true, 1), (61, true, 56), (62, true, 4), (64, true, 4), (66, true, 4), (71, true, 2), (73, true, 2), (75, true, 8), (79, true, 8), (80, true, 4), (83, true, 8), (84, true, 3), (85, true, 1), (89, true, 4), (93, true, 4), (96, true, 4), (98, true, 1), (99, true, 3), (100, true, 2), (102, true, 3), (103, true, 3), (104, true, 4), (105, true, 3), (106, true, 3), (109, false, 1), (112, true, 7), (114, true, 3), (115, true, 2), (116, true, 6), (117, true, 6), (118, true, 7), (119, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse300_subset r hr


end ProofLab.Erdos1011N41
