import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse221

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf442 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse221)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 2), (16, true, 2), (18, true, 1), (21, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 4), (30, true, 44), (31, true, 20), (34, true, 10), (36, true, 2), (37, true, 10), (39, true, 1), (40, true, 42), (42, true, 1), (43, true, 1), (45, true, 2), (46, true, 2), (47, true, 64), (48, true, 2), (49, true, 10), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 4), (55, true, 8), (58, true, 1), (61, true, 1), (63, true, 1), (64, true, 2), (65, true, 2), (67, true, 2), (70, true, 2), (71, true, 4), (73, true, 1), (75, true, 2), (76, true, 2), (78, true, 2), (80, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (86, true, 2), (87, true, 2), (88, true, 4), (89, true, 2), (90, true, 2), (92, true, 4), (93, true, 2), (94, true, 4), (95, true, 4), (98, true, 1), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 44), (106, true, 68), (107, true, 20), (108, true, 10), (109, false, 10), (110, false, 42), (111, false, 10), (112, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse221_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf443 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse221)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 2), (4, true, 6), (5, true, 6), (8, true, 4), (9, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (15, true, 6), (17, true, 6), (19, true, 4), (20, true, 4), (22, true, 4), (24, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 12), (31, true, 48), (32, true, 138), (33, true, 6), (34, true, 10), (35, true, 4), (36, true, 6), (37, true, 42), (38, true, 4), (40, true, 78), (41, true, 4), (44, true, 4), (45, true, 6), (47, true, 132), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 12), (56, true, 6), (57, true, 56), (58, true, 2), (59, true, 2), (60, true, 54), (61, true, 2), (62, true, 2), (63, true, 4), (64, true, 6), (66, true, 6), (68, true, 6), (69, true, 6), (72, true, 12), (73, true, 6), (74, true, 4), (76, true, 6), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 6), (84, true, 2), (85, true, 2), (86, true, 6), (87, true, 6), (88, true, 12), (89, true, 6), (91, true, 6), (92, true, 12), (93, true, 6), (94, true, 12), (96, true, 12), (97, true, 1), (98, true, 2), (99, true, 4), (100, true, 6), (101, true, 6), (102, true, 6), (106, true, 138), (107, true, 192), (108, true, 10), (109, false, 42), (110, false, 78), (111, false, 6), (112, true, 62), (113, false, 4), (114, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse221_subset r hr


end ProofLab.Erdos1011N41
