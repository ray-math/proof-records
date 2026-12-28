import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse92

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf184 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse92)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (13, true, 16), (14, true, 16), (16, true, 6), (17, true, 5), (18, true, 11), (21, true, 11), (23, true, 16), (24, true, 16), (26, true, 16), (28, true, 16), (30, true, 16), (31, true, 16), (32, true, 128), (33, true, 320), (34, true, 192), (35, true, 336), (36, true, 16), (37, true, 16), (38, true, 16), (40, true, 9), (41, true, 2), (42, true, 48), (45, true, 5), (46, true, 6), (48, true, 5), (49, true, 6), (50, true, 16), (52, true, 16), (53, true, 16), (55, true, 16), (56, true, 32), (58, true, 11), (61, true, 11), (63, true, 11), (64, true, 16), (66, true, 16), (67, true, 16), (69, true, 16), (70, true, 32), (73, true, 27), (75, true, 16), (78, true, 12), (79, true, 15), (80, true, 1), (81, true, 5), (83, true, 16), (85, true, 11), (88, true, 5), (89, true, 1), (90, true, 16), (92, true, 16), (93, true, 32), (95, true, 16), (96, true, 16), (98, true, 32), (99, true, 16), (100, true, 32), (101, true, 32), (102, true, 3), (103, true, 5), (104, true, 16), (105, true, 336), (106, true, 128), (107, true, 16), (108, true, 16), (109, false, 128), (114, false, 320), (116, true, 528), (117, true, 32), (118, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse92_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf185 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse92)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (15, true, 16), (16, true, 5), (17, true, 6), (19, true, 11), (20, true, 4), (21, true, 7), (22, true, 16), (25, true, 16), (27, true, 16), (28, true, 16), (29, true, 16), (31, true, 16), (32, true, 320), (33, true, 128), (34, true, 400), (35, true, 144), (36, true, 16), (37, true, 16), (39, true, 16), (40, true, 11), (43, true, 16), (44, true, 16), (45, true, 11), (47, true, 6), (48, true, 5), (51, true, 16), (52, true, 16), (54, true, 16), (55, true, 16), (57, true, 32), (59, true, 11), (60, true, 64), (62, true, 11), (63, true, 11), (65, true, 16), (66, true, 16), (68, true, 16), (69, true, 16), (71, true, 32), (72, true, 10), (74, true, 17), (75, true, 16), (76, true, 5), (77, true, 5), (79, true, 17), (82, true, 6), (84, true, 9), (86, true, 18), (87, true, 6), (91, true, 16), (92, true, 16), (94, true, 32), (95, true, 16), (97, true, 16), (98, true, 32), (99, true, 16), (100, true, 32), (101, true, 32), (102, true, 3), (103, true, 5), (105, true, 144), (106, true, 336), (107, true, 16), (108, true, 16), (109, false, 320), (114, false, 128), (116, true, 544), (117, true, 32), (118, true, 32), (119, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse92_subset r hr


end ProofLab.Erdos1011N41
