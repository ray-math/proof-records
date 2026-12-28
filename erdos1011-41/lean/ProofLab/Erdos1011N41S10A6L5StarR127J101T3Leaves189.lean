import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse189

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf378 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse189)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (11, true, 12), (12, true, 12), (15, true, 12), (16, true, 10), (18, true, 12), (19, true, 2), (20, true, 8), (21, true, 12), (22, true, 6), (23, true, 4), (28, true, 8), (29, true, 2), (30, true, 12), (31, true, 12), (32, true, 12), (34, true, 12), (36, true, 12), (39, true, 12), (41, true, 324), (45, true, 22), (47, true, 22), (49, true, 22), (56, true, 12), (57, true, 10), (59, true, 2), (60, true, 12), (61, true, 8), (62, true, 10), (63, true, 12), (65, true, 6), (66, true, 12), (67, true, 4), (72, true, 12), (73, true, 10), (76, true, 44), (80, true, 44), (82, true, 22), (85, true, 44), (86, true, 12), (87, true, 10), (90, true, 4), (92, true, 18), (96, true, 22), (99, true, 22), (100, true, 12), (102, true, 10), (103, true, 11), (105, true, 12), (106, true, 12), (107, true, 12), (108, true, 12), (109, true, 12), (110, true, 12), (113, true, 24), (116, true, 12), (117, true, 12), (118, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse189_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf379 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse189)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 8), (10, true, 2), (13, true, 2), (14, true, 2), (17, true, 1), (19, true, 1), (21, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (30, true, 4), (32, true, 30), (33, true, 2), (34, true, 42), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (42, true, 60), (43, true, 18), (44, true, 1), (46, true, 1), (48, true, 1), (50, true, 40), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (58, true, 10), (61, true, 1), (64, true, 1), (67, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (74, true, 1), (75, true, 2), (77, true, 2), (78, true, 1), (79, true, 1), (81, true, 1), (83, true, 2), (84, true, 1), (88, true, 2), (89, true, 2), (91, true, 4), (93, true, 2), (94, true, 2), (95, true, 4), (97, true, 2), (98, true, 4), (101, true, 4), (104, true, 1), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (112, false, 40), (113, true, 74), (114, true, 2), (116, true, 2), (117, true, 4), (118, true, 60), (119, false, 18), (120, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse189_subset r hr


end ProofLab.Erdos1011N41
