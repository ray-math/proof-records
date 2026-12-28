import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse295

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf590 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse295)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 2), (15, true, 2), (16, true, 1), (18, true, 1), (20, true, 1), (23, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 4), (32, true, 2), (33, true, 2), (35, true, 38), (37, true, 24), (38, true, 40), (39, true, 2), (40, true, 2), (42, true, 1), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 2), (48, true, 1), (49, true, 22), (50, true, 1), (51, true, 22), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 4), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 2), (67, true, 2), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 1), (75, true, 2), (77, true, 1), (78, true, 2), (80, true, 1), (81, true, 2), (83, true, 2), (84, true, 2), (85, true, 4), (86, true, 1), (87, true, 1), (88, true, 2), (89, true, 4), (90, true, 2), (92, true, 4), (94, true, 4), (95, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 38), (100, true, 2), (103, true, 2), (104, false, 38), (107, true, 28), (110, true, 64), (111, true, 2), (112, true, 2), (113, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse295_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf591 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse295)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 1), (19, true, 1), (21, true, 1), (22, true, 2), (25, true, 2), (27, true, 2), (29, true, 2), (31, true, 4), (33, true, 2), (34, true, 62), (35, true, 38), (36, true, 2), (39, true, 2), (40, true, 2), (41, true, 1), (43, true, 1), (45, true, 2), (48, true, 2), (49, true, 24), (50, true, 1), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 22), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (61, true, 1), (64, true, 1), (65, true, 1), (66, true, 2), (67, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 1), (75, true, 2), (76, true, 1), (77, true, 2), (79, true, 1), (81, true, 2), (82, true, 2), (84, true, 2), (85, true, 4), (87, true, 2), (88, true, 2), (89, true, 4), (91, true, 2), (93, true, 4), (94, true, 4), (95, true, 1), (97, true, 2), (98, true, 2), (99, true, 40), (100, true, 2), (101, true, 2), (103, true, 64), (104, false, 38), (105, true, 2), (107, true, 28), (112, true, 2), (113, true, 4), (114, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse295_subset r hr


end ProofLab.Erdos1011N41
