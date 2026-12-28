import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse213

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf426 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse213)
    (cert := [(0, true, 45), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (11, true, 1), (12, true, 1), (16, true, 3), (17, true, 3), (20, true, 3), (22, true, 1), (24, true, 1), (26, true, 1), (27, true, 1), (30, true, 5), (31, true, 2), (32, true, 39), (39, true, 1), (42, true, 3), (44, true, 6), (45, true, 45), (46, true, 3), (48, true, 3), (49, true, 6), (50, true, 3), (51, true, 6), (52, true, 3), (53, true, 6), (54, true, 6), (55, true, 45), (58, true, 1), (59, true, 5), (60, true, 6), (61, true, 1), (63, true, 1), (65, true, 1), (67, true, 7), (70, true, 3), (71, true, 6), (72, true, 3), (73, true, 3), (76, true, 1), (78, true, 1), (80, true, 1), (82, true, 1), (84, true, 7), (86, true, 3), (87, true, 6), (91, true, 1), (92, true, 6), (93, true, 3), (96, true, 3), (97, true, 3), (98, true, 3), (102, true, 1), (105, true, 1), (107, true, 7), (108, true, 1), (110, true, 1), (112, true, 7), (114, true, 1), (116, true, 7), (118, true, 3), (119, true, 4), (122, true, 1), (123, true, 2), (124, true, 39), (126, true, 45), (127, true, 6), (128, true, 6), (131, true, 51), (132, false, 39), (133, true, 24), (140, true, 51), (141, true, 11), (142, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse213_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf427 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse213)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 36), (8, true, 8), (9, true, 2), (10, true, 8), (11, true, 10), (13, true, 4), (14, true, 6), (15, true, 2), (16, true, 8), (17, true, 2), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 10), (23, true, 10), (25, true, 10), (28, true, 8), (29, true, 2), (30, true, 20), (33, true, 110), (34, true, 8), (35, true, 64), (36, true, 28), (37, true, 28), (38, true, 200), (40, true, 10), (41, true, 102), (42, true, 6), (43, true, 4), (46, true, 6), (47, true, 4), (48, true, 10), (54, true, 8), (56, true, 92), (57, true, 10), (62, true, 10), (64, true, 10), (66, true, 10), (68, true, 20), (69, true, 4), (70, true, 6), (72, true, 10), (73, true, 6), (74, true, 4), (75, true, 8), (77, true, 2), (79, true, 10), (81, true, 10), (83, true, 10), (85, true, 20), (88, true, 18), (89, true, 2), (90, true, 10), (93, true, 20), (94, true, 8), (95, true, 2), (97, true, 20), (99, true, 8), (100, true, 2), (101, true, 10), (103, true, 8), (104, true, 2), (106, true, 20), (109, true, 10), (111, true, 10), (113, true, 20), (115, true, 10), (117, true, 20), (120, true, 20), (121, true, 5), (125, true, 8), (126, true, 8), (128, true, 8), (130, false, 28), (131, true, 100), (132, true, 182), (133, false, 200), (134, false, 28), (136, false, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse213_subset r hr


end ProofLab.Erdos1011N41
