import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse129

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf258 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse129)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 6), (3, true, 6), (4, true, 40), (5, true, 6), (7, true, 6), (9, true, 6), (11, true, 4), (12, true, 6), (14, true, 6), (16, true, 6), (17, true, 2), (18, true, 2), (20, true, 6), (22, true, 6), (24, true, 6), (25, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (32, true, 4), (33, true, 4), (34, true, 48), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 58), (40, true, 2), (41, true, 6), (42, true, 6), (43, true, 6), (46, true, 2), (48, true, 2), (49, true, 6), (50, true, 6), (52, true, 6), (53, true, 112), (56, true, 2), (57, true, 2), (58, true, 8), (59, true, 34), (62, true, 6), (64, true, 16), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (72, true, 8), (73, true, 12), (76, true, 2), (78, true, 12), (79, true, 6), (81, true, 6), (84, true, 6), (85, true, 6), (87, true, 2), (88, true, 2), (90, true, 8), (91, true, 2), (92, true, 2), (93, true, 8), (94, true, 2), (95, true, 8), (96, true, 8), (97, true, 1), (98, true, 2), (99, true, 4), (100, true, 48), (101, true, 6), (102, true, 6), (103, true, 64), (106, false, 48), (108, true, 6), (109, false, 58), (110, true, 130), (112, true, 12), (113, true, 10), (115, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse129_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf259 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse129)
    (cert := [(0, true, 6), (1, true, 2), (6, true, 6), (7, true, 6), (8, true, 6), (10, true, 4), (12, true, 6), (13, true, 6), (14, true, 2), (15, true, 4), (16, true, 6), (17, true, 2), (18, true, 2), (19, true, 4), (21, true, 2), (22, true, 6), (23, true, 6), (26, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (32, true, 6), (33, true, 2), (34, true, 20), (36, true, 6), (38, true, 46), (39, true, 2), (41, true, 6), (42, true, 6), (43, true, 4), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 2), (49, true, 6), (50, true, 6), (51, true, 40), (52, true, 6), (53, true, 72), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 8), (60, true, 6), (61, true, 34), (63, true, 6), (64, true, 40), (65, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 6), (71, true, 2), (73, true, 6), (74, true, 4), (75, true, 2), (76, true, 2), (77, true, 12), (80, true, 6), (82, true, 10), (83, true, 2), (85, true, 6), (86, true, 2), (89, true, 2), (90, true, 8), (91, true, 2), (92, true, 2), (93, true, 8), (94, true, 2), (95, true, 8), (96, true, 8), (97, true, 1), (98, true, 2), (99, true, 4), (100, true, 26), (101, true, 6), (103, true, 52), (104, true, 6), (106, false, 20), (109, false, 46), (110, true, 132), (112, true, 6), (113, true, 40), (114, false, 4), (116, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse129_subset r hr


end ProofLab.Erdos1011N41
