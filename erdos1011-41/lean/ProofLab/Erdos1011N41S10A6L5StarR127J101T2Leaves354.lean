import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse354

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf708 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse354)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (11, true, 2), (13, true, 2), (14, true, 12), (15, true, 12), (17, true, 12), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 14), (23, true, 12), (24, true, 12), (25, true, 12), (27, true, 88), (30, true, 2), (31, true, 126), (32, true, 78), (33, true, 12), (36, true, 12), (38, true, 12), (39, true, 60), (40, true, 48), (41, true, 60), (42, true, 48), (43, true, 12), (44, true, 2), (45, true, 12), (46, true, 12), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 14), (51, true, 12), (53, true, 12), (55, true, 12), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 10), (62, true, 4), (63, true, 24), (64, true, 60), (65, true, 60), (66, true, 48), (67, true, 2), (68, true, 12), (69, true, 12), (70, true, 12), (73, true, 24), (75, true, 48), (76, true, 2), (77, true, 2), (79, true, 14), (80, true, 2), (81, true, 2), (82, true, 14), (83, true, 2), (84, true, 14), (85, true, 6), (86, true, 8), (88, true, 1), (89, true, 5), (91, true, 12), (92, true, 12), (93, true, 12), (94, true, 12), (96, true, 88), (98, true, 24), (99, true, 126), (100, false, 78), (101, true, 12), (102, false, 60), (104, true, 12), (106, true, 24), (108, true, 168), (109, true, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse354_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf709 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse354)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 2), (14, true, 4), (15, true, 4), (16, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 6), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 52), (28, true, 24), (29, true, 4), (30, true, 2), (31, true, 56), (32, true, 50), (34, true, 4), (35, true, 4), (37, true, 2), (43, true, 4), (44, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 6), (52, true, 4), (54, true, 4), (56, true, 2), (57, true, 20), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 6), (66, true, 8), (67, true, 2), (69, true, 8), (71, true, 4), (72, true, 2), (74, true, 6), (76, true, 2), (78, true, 2), (79, true, 6), (80, true, 2), (81, true, 2), (82, true, 6), (83, true, 2), (84, true, 6), (87, true, 6), (88, true, 1), (89, true, 1), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (96, true, 52), (97, true, 24), (98, true, 8), (99, true, 56), (100, false, 50), (101, true, 4), (102, false, 4), (104, true, 8), (105, true, 4), (106, false, 6), (108, false, 4), (109, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse354_subset r hr


end ProofLab.Erdos1011N41
