import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse152

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf304 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse152)
    (cert := [(0, true, 14), (1, true, 2), (2, true, 2), (3, true, 14), (4, true, 12), (6, true, 12), (8, true, 14), (10, true, 14), (11, true, 14), (13, true, 14), (14, true, 14), (17, true, 14), (18, true, 14), (19, true, 12), (20, true, 1), (22, true, 13), (26, true, 13), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (33, true, 14), (36, true, 266), (38, true, 14), (40, true, 14), (41, true, 14), (42, true, 350), (43, true, 84), (44, true, 70), (46, true, 14), (48, true, 13), (49, true, 1), (50, true, 12), (51, true, 2), (52, true, 11), (53, true, 70), (54, true, 14), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 28), (60, true, 13), (63, true, 13), (65, true, 1), (66, true, 12), (68, true, 14), (69, true, 14), (70, true, 14), (71, true, 14), (74, true, 28), (75, true, 27), (76, true, 14), (77, true, 5), (78, true, 8), (79, true, 14), (80, true, 2), (81, true, 1), (82, true, 9), (84, true, 14), (85, true, 13), (86, true, 12), (88, true, 14), (89, true, 14), (90, true, 28), (92, true, 14), (93, true, 14), (94, true, 28), (96, true, 14), (97, true, 28), (100, true, 28), (102, true, 6), (104, true, 1), (105, true, 14), (106, true, 70), (107, true, 280), (108, true, 14), (109, true, 14), (110, false, 266), (112, true, 14), (113, false, 70), (114, true, 84), (115, false, 70), (119, true, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse152_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf305 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse152)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (11, true, 12), (12, true, 10), (15, true, 12), (16, true, 12), (19, true, 12), (20, true, 6), (21, true, 4), (22, true, 12), (23, true, 2), (24, true, 8), (25, true, 12), (26, true, 10), (32, true, 2), (34, true, 12), (35, true, 8), (37, true, 12), (39, true, 12), (45, true, 12), (47, true, 384), (48, true, 22), (50, true, 22), (52, true, 22), (59, true, 22), (60, true, 6), (61, true, 12), (62, true, 4), (63, true, 10), (64, true, 12), (65, true, 2), (66, true, 12), (67, true, 8), (72, true, 10), (73, true, 12), (75, true, 44), (78, true, 44), (83, true, 22), (85, true, 44), (87, true, 22), (91, true, 22), (95, true, 22), (98, true, 4), (99, true, 18), (101, true, 22), (103, true, 11), (105, true, 12), (107, true, 12), (108, true, 12), (109, true, 12), (112, true, 24), (118, true, 12), (119, false, 384)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse152_subset r hr


end ProofLab.Erdos1011N41
