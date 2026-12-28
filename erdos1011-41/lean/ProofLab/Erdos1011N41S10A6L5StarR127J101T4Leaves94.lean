import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse94

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf188 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse94)
    (cert := [(0, true, 144), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 18), (8, true, 4), (10, true, 2), (11, true, 2), (13, true, 11), (15, true, 11), (18, true, 11), (19, true, 4), (21, true, 4), (24, true, 4), (27, true, 4), (28, true, 10), (29, true, 16), (31, true, 144), (32, true, 144), (33, true, 122), (34, true, 22), (35, true, 22), (38, true, 22), (40, true, 22), (41, true, 4), (44, true, 11), (45, true, 22), (46, true, 22), (47, true, 11), (48, true, 11), (50, true, 22), (52, true, 4), (53, true, 4), (55, true, 4), (57, true, 4), (59, true, 26), (62, true, 11), (64, true, 11), (66, true, 11), (67, true, 4), (68, true, 4), (70, true, 4), (72, true, 4), (74, true, 26), (76, true, 22), (77, true, 11), (79, true, 4), (81, true, 22), (82, true, 11), (84, true, 11), (85, true, 22), (87, true, 4), (88, true, 4), (89, true, 26), (90, true, 4), (92, true, 4), (94, true, 26), (96, true, 2), (97, true, 2), (99, true, 6), (100, true, 20), (102, true, 2), (104, true, 9), (105, true, 144), (106, true, 144), (107, true, 22), (108, true, 22), (109, true, 22), (110, false, 26), (111, true, 288), (112, false, 122), (113, true, 22), (114, true, 44), (116, true, 22), (117, true, 22), (118, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse94_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf189 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse94)
    (cert := [(0, true, 33), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (7, true, 8), (8, true, 2), (9, true, 3), (12, true, 5), (14, true, 4), (16, true, 4), (17, true, 4), (20, true, 5), (22, true, 2), (23, true, 3), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 6), (29, true, 3), (30, true, 4), (31, true, 33), (32, true, 33), (33, true, 25), (34, true, 8), (36, true, 8), (37, true, 8), (39, true, 102), (42, true, 5), (43, true, 4), (47, true, 4), (49, true, 4), (50, true, 8), (51, true, 8), (52, true, 5), (54, true, 5), (56, true, 5), (58, true, 5), (60, true, 13), (61, true, 4), (63, true, 4), (65, true, 4), (67, true, 5), (69, true, 5), (71, true, 5), (73, true, 5), (75, true, 13), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 5), (80, true, 4), (83, true, 8), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 5), (88, true, 5), (89, true, 13), (91, true, 5), (93, true, 5), (95, true, 13), (98, true, 5), (101, true, 13), (102, true, 1), (103, true, 3), (105, true, 33), (106, true, 33), (107, true, 8), (108, true, 8), (109, true, 8), (110, false, 13), (111, true, 66), (112, false, 25), (113, true, 16), (114, true, 8), (115, true, 16), (116, false, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse94_subset r hr


end ProofLab.Erdos1011N41
