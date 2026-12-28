import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse33)
    (cert := [(0, true, 130), (1, true, 130), (2, true, 130), (5, true, 130), (6, true, 130), (7, true, 130), (8, true, 130), (9, true, 100), (10, true, 130), (12, true, 30), (14, true, 30), (15, true, 30), (18, true, 78), (19, true, 78), (21, true, 78), (22, true, 20), (24, true, 10), (27, true, 30), (28, true, 30), (30, true, 30), (32, true, 90), (33, true, 70), (35, true, 130), (36, true, 1230), (37, true, 1100), (38, true, 130), (39, true, 130), (41, true, 30), (43, true, 78), (44, true, 26), (45, true, 52), (49, true, 30), (51, true, 30), (52, true, 30), (54, true, 30), (56, true, 160), (58, true, 52), (60, true, 26), (62, true, 78), (64, true, 78), (65, true, 30), (67, true, 30), (68, true, 30), (70, true, 30), (72, true, 160), (74, true, 52), (77, true, 130), (78, true, 26), (79, true, 30), (81, true, 130), (83, true, 78), (84, true, 26), (85, true, 130), (86, true, 52), (87, true, 26), (89, true, 26), (90, true, 30), (92, true, 30), (94, true, 160), (96, true, 30), (97, true, 30), (98, true, 160), (99, true, 30), (100, true, 50), (101, true, 40), (102, true, 70), (103, true, 160), (105, true, 13), (106, true, 15), (107, true, 37), (108, true, 130), (109, true, 130), (110, true, 1230), (111, true, 130), (112, true, 130), (118, true, 1360), (119, true, 260), (120, false, 1100), (121, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse33_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse33)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (11, true, 16), (12, true, 16), (13, true, 2), (14, true, 8), (16, true, 10), (17, true, 8), (20, true, 8), (21, true, 8), (23, true, 6), (25, true, 4), (26, true, 10), (28, true, 4), (29, true, 6), (31, true, 10), (32, true, 8), (33, true, 16), (34, true, 2), (35, true, 16), (36, true, 312), (37, true, 50), (38, true, 16), (39, true, 16), (40, true, 246), (42, true, 10), (43, true, 8), (44, true, 8), (46, true, 16), (47, true, 8), (48, true, 16), (50, true, 10), (51, true, 10), (53, true, 10), (55, true, 10), (57, true, 26), (59, true, 8), (61, true, 8), (63, true, 8), (66, true, 10), (67, true, 10), (69, true, 10), (71, true, 10), (73, true, 26), (75, true, 16), (76, true, 8), (79, true, 10), (80, true, 8), (82, true, 16), (87, true, 8), (88, true, 16), (91, true, 10), (93, true, 10), (95, true, 26), (96, true, 10), (97, true, 10), (98, true, 26), (99, true, 10), (102, true, 26), (104, true, 26), (106, true, 5), (107, true, 3), (108, true, 16), (109, true, 16), (110, true, 66), (111, true, 262), (118, true, 328), (119, true, 32), (120, false, 50), (121, true, 32), (124, false, 246)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse33_subset r hr


end ProofLab.Erdos1011N41
