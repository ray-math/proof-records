import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse278

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf556 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse278)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (9, true, 78), (10, true, 6), (11, true, 6), (12, true, 12), (13, true, 12), (16, true, 11), (17, true, 1), (18, true, 10), (19, true, 12), (21, true, 6), (22, true, 12), (24, true, 6), (25, true, 6), (26, true, 12), (27, true, 11), (28, true, 9), (29, true, 2), (30, true, 11), (31, true, 11), (33, true, 3), (34, true, 26), (36, true, 66), (37, true, 66), (38, true, 12), (39, true, 267), (40, true, 255), (41, true, 12), (42, true, 78), (43, true, 264), (44, true, 11), (46, true, 18), (47, true, 18), (48, true, 120), (49, true, 11), (50, true, 11), (51, true, 11), (52, true, 11), (53, true, 29), (55, true, 12), (57, true, 6), (58, true, 12), (60, true, 6), (62, true, 18), (64, true, 11), (65, true, 11), (66, true, 11), (67, true, 11), (70, true, 29), (71, true, 36), (72, true, 11), (73, true, 36), (74, true, 18), (75, true, 36), (77, true, 18), (79, true, 11), (80, true, 11), (81, true, 29), (83, true, 11), (84, true, 11), (85, true, 29), (87, true, 1), (88, true, 28), (90, true, 29), (92, true, 2), (93, true, 7), (95, true, 12), (96, true, 12), (98, true, 267), (99, true, 12), (101, true, 279), (102, false, 255), (103, true, 90), (104, false, 18), (105, true, 264), (106, false, 66), (107, false, 11), (108, false, 120), (109, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse278_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf557 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse278)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (11, true, 10), (14, true, 12), (15, true, 12), (19, true, 12), (20, true, 2), (21, true, 8), (22, true, 12), (23, true, 6), (24, true, 4), (25, true, 12), (26, true, 10), (32, true, 2), (34, true, 8), (35, true, 12), (38, true, 12), (39, true, 12), (41, true, 12), (43, true, 12), (45, true, 338), (46, true, 22), (47, true, 22), (54, true, 22), (55, true, 10), (56, true, 12), (58, true, 6), (59, true, 12), (60, true, 4), (61, true, 2), (62, true, 12), (63, true, 8), (68, true, 10), (69, true, 12), (71, true, 44), (73, true, 44), (74, true, 22), (76, true, 44), (78, true, 22), (82, true, 22), (86, true, 22), (87, true, 12), (88, true, 4), (89, true, 6), (91, true, 22), (94, true, 11), (96, true, 12), (97, true, 12), (98, true, 12), (99, true, 12), (101, true, 24), (103, true, 12), (104, false, 22), (105, true, 12), (111, false, 338)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse278_subset r hr


end ProofLab.Erdos1011N41
