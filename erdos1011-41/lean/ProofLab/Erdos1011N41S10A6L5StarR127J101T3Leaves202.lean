import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse202

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf404 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse202)
    (cert := [(0, true, 45), (1, true, 6), (2, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (11, true, 1), (13, true, 1), (14, true, 3), (16, true, 3), (17, true, 3), (19, true, 1), (20, true, 1), (22, true, 1), (25, true, 1), (26, true, 2), (27, true, 5), (30, true, 39), (31, true, 5), (34, true, 6), (35, true, 6), (36, true, 1), (37, true, 3), (38, true, 6), (41, true, 3), (43, true, 3), (45, true, 6), (46, true, 45), (47, true, 6), (48, true, 1), (50, true, 6), (51, true, 1), (53, true, 1), (56, true, 1), (57, true, 7), (59, true, 3), (61, true, 6), (62, true, 45), (63, true, 6), (64, true, 3), (66, true, 3), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 7), (73, true, 3), (75, true, 6), (76, true, 1), (77, true, 3), (79, true, 6), (80, true, 3), (81, true, 6), (84, true, 1), (86, true, 1), (87, true, 7), (88, true, 1), (91, true, 1), (92, true, 7), (94, true, 1), (96, true, 7), (98, true, 3), (100, true, 4), (102, true, 1), (103, true, 2), (104, true, 39), (105, true, 6), (106, true, 45), (107, true, 6), (108, true, 6), (109, true, 6), (112, true, 57), (113, false, 39), (117, true, 5), (119, true, 6), (122, true, 6), (123, true, 12), (124, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse202_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf405 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse202)
    (cert := [(0, true, 20), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (28, true, 4), (29, true, 22), (30, true, 20), (31, true, 42), (32, true, 2), (33, true, 1), (36, true, 2), (37, true, 1), (38, true, 2), (39, true, 22), (40, true, 42), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (48, true, 2), (49, true, 40), (52, true, 2), (54, true, 2), (55, true, 2), (58, true, 4), (60, true, 1), (65, true, 1), (66, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (71, true, 2), (72, true, 4), (73, true, 1), (74, true, 2), (76, true, 2), (77, true, 2), (78, true, 1), (82, true, 1), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 4), (89, true, 2), (90, true, 2), (93, true, 4), (95, true, 2), (97, true, 4), (99, true, 4), (101, true, 1), (104, true, 20), (105, true, 2), (106, true, 22), (107, true, 2), (108, true, 2), (109, true, 2), (110, true, 22), (112, true, 2), (113, false, 20), (117, true, 42), (119, true, 66), (120, true, 3), (121, true, 3), (122, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse202_subset r hr


end ProofLab.Erdos1011N41
