import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse427

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf854 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse427)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 56), (8, true, 14), (9, true, 14), (11, true, 2), (12, true, 2), (14, true, 14), (16, true, 14), (17, true, 14), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 16), (27, true, 14), (29, true, 14), (30, true, 12), (31, true, 44), (32, true, 178), (33, true, 42), (34, true, 42), (36, true, 2), (38, true, 124), (39, true, 14), (40, true, 14), (42, true, 30), (43, true, 14), (45, true, 14), (47, true, 2), (48, true, 80), (49, true, 2), (50, true, 2), (52, true, 2), (54, true, 16), (56, true, 14), (59, true, 14), (60, true, 14), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 4), (66, true, 12), (67, true, 14), (69, true, 14), (70, true, 2), (72, true, 28), (74, true, 14), (76, true, 28), (78, true, 14), (79, true, 2), (81, true, 2), (82, true, 16), (83, true, 2), (85, true, 2), (86, true, 16), (87, true, 2), (88, true, 16), (89, true, 16), (90, true, 1), (91, true, 6), (93, true, 14), (94, true, 14), (95, true, 14), (97, true, 14), (99, true, 12), (100, true, 222), (102, true, 124), (103, true, 14), (105, false, 30), (106, true, 28), (107, false, 80), (108, false, 42), (109, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse427_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf855 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse427)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 7), (11, true, 2), (12, true, 2), (13, true, 1), (15, true, 1), (18, true, 1), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 12), (31, true, 30), (32, true, 31), (35, true, 2), (37, true, 2), (38, true, 61), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 28), (43, true, 1), (44, true, 1), (46, true, 2), (47, true, 2), (48, true, 29), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (55, true, 10), (57, true, 1), (58, true, 1), (60, true, 1), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 4), (67, true, 1), (68, true, 2), (70, true, 2), (71, true, 1), (73, true, 2), (75, true, 1), (77, true, 2), (80, true, 2), (81, true, 2), (82, true, 4), (83, true, 2), (84, true, 2), (86, true, 4), (87, true, 2), (88, true, 4), (89, true, 4), (92, true, 1), (93, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (99, true, 12), (100, true, 61), (101, true, 2), (102, true, 61), (103, true, 2), (104, true, 3), (105, false, 28), (106, true, 4), (107, false, 29), (109, true, 2), (110, false, 2), (111, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse427_subset r hr


end ProofLab.Erdos1011N41
