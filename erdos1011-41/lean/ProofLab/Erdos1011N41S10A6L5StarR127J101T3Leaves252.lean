import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse252

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf504 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse252)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 10), (12, true, 12), (13, true, 12), (16, true, 12), (17, true, 6), (18, true, 4), (19, true, 12), (20, true, 2), (21, true, 8), (22, true, 12), (23, true, 10), (28, true, 2), (29, true, 12), (30, true, 8), (31, true, 12), (32, true, 12), (34, true, 12), (36, true, 12), (38, true, 360), (41, true, 22), (44, true, 22), (46, true, 22), (53, true, 22), (54, true, 6), (55, true, 12), (56, true, 4), (57, true, 10), (58, true, 12), (59, true, 2), (60, true, 12), (61, true, 8), (66, true, 10), (68, true, 12), (71, true, 44), (75, true, 44), (76, true, 22), (79, true, 44), (80, true, 22), (83, true, 12), (85, true, 10), (89, true, 22), (92, true, 4), (93, true, 18), (95, true, 22), (96, true, 11), (98, true, 12), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 24), (103, true, 12), (108, true, 12), (111, false, 360)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse252_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf505 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse252)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (17, true, 1), (19, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 4), (31, true, 22), (32, true, 54), (33, true, 10), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 54), (40, true, 1), (42, true, 10), (43, true, 1), (45, true, 1), (47, true, 42), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (54, true, 1), (57, true, 1), (60, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 4), (69, true, 2), (70, true, 1), (72, true, 2), (73, true, 1), (74, true, 2), (77, true, 2), (78, true, 1), (81, true, 2), (82, true, 2), (84, true, 4), (86, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (91, true, 4), (94, true, 4), (97, true, 1), (98, true, 12), (99, true, 12), (100, true, 2), (101, true, 2), (102, true, 76), (103, true, 4), (104, false, 10), (108, true, 2), (109, false, 10), (110, false, 42), (111, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse252_subset r hr


end ProofLab.Erdos1011N41
