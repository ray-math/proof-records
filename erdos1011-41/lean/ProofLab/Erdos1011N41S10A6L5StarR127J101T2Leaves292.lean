import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse292

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf584 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse292)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 2), (12, true, 2), (13, true, 1), (15, true, 1), (17, true, 1), (20, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 4), (29, true, 2), (31, true, 38), (32, true, 2), (33, true, 24), (34, true, 40), (35, true, 2), (36, true, 2), (38, true, 1), (40, true, 1), (41, true, 1), (42, true, 2), (43, true, 2), (44, true, 1), (45, true, 22), (46, true, 1), (47, true, 22), (50, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 4), (58, true, 1), (59, true, 1), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 1), (65, true, 1), (67, true, 2), (68, true, 4), (69, true, 2), (70, true, 1), (71, true, 2), (73, true, 1), (74, true, 2), (76, true, 1), (77, true, 2), (79, true, 2), (80, true, 2), (81, true, 4), (82, true, 1), (83, true, 1), (84, true, 2), (85, true, 4), (86, true, 2), (88, true, 4), (90, true, 4), (91, true, 1), (92, true, 2), (93, true, 2), (94, true, 40), (95, true, 2), (98, true, 2), (99, false, 38), (100, true, 2), (102, true, 28), (105, true, 64), (107, true, 2), (108, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse292_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf585 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse292)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 4), (29, true, 2), (30, true, 62), (31, true, 38), (32, true, 2), (35, true, 2), (36, true, 2), (37, true, 1), (39, true, 1), (41, true, 2), (44, true, 2), (45, true, 24), (46, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 22), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 4), (57, true, 1), (60, true, 1), (61, true, 1), (62, true, 2), (63, true, 2), (66, true, 2), (67, true, 2), (68, true, 4), (69, true, 2), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (75, true, 1), (77, true, 2), (78, true, 2), (80, true, 2), (81, true, 4), (83, true, 2), (84, true, 2), (85, true, 4), (87, true, 2), (89, true, 4), (90, true, 4), (91, true, 1), (92, true, 2), (93, true, 2), (94, true, 40), (95, true, 2), (96, true, 2), (98, true, 64), (99, false, 38), (100, true, 2), (102, true, 28), (107, true, 2), (108, true, 4), (109, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse292_subset r hr


end ProofLab.Erdos1011N41
