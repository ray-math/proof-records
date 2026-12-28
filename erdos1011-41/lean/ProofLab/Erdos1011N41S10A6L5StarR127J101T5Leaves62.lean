import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse62

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf124 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse62)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 10), (11, true, 12), (12, true, 12), (15, true, 12), (16, true, 10), (17, true, 12), (18, true, 6), (19, true, 4), (20, true, 12), (21, true, 2), (22, true, 8), (27, true, 8), (28, true, 2), (29, true, 12), (30, true, 12), (31, true, 12), (32, true, 12), (33, true, 12), (35, true, 12), (37, true, 336), (41, true, 22), (43, true, 22), (45, true, 22), (52, true, 22), (53, true, 2), (54, true, 12), (55, true, 8), (56, true, 6), (57, true, 12), (58, true, 4), (59, true, 10), (60, true, 12), (65, true, 10), (66, true, 12), (69, true, 44), (74, true, 44), (75, true, 22), (78, true, 44), (79, true, 22), (83, true, 12), (84, true, 10), (87, true, 4), (88, true, 12), (89, true, 6), (92, true, 22), (95, true, 22), (96, true, 11), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 12), (104, true, 12), (105, true, 36), (106, true, 12), (110, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse62_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf125 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse62)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (9, true, 6), (10, true, 6), (13, true, 1), (14, true, 1), (16, true, 3), (19, true, 3), (20, true, 3), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 7), (30, true, 51), (31, true, 6), (32, true, 12), (33, true, 6), (34, true, 6), (35, true, 5), (36, true, 1), (38, true, 57), (39, true, 45), (40, true, 3), (42, true, 3), (44, true, 3), (46, true, 6), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 7), (53, true, 3), (58, true, 3), (59, true, 3), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 3), (66, true, 4), (67, true, 3), (68, true, 3), (70, true, 3), (71, true, 1), (72, true, 3), (73, true, 6), (76, true, 3), (77, true, 6), (80, true, 1), (81, true, 1), (82, true, 7), (85, true, 1), (86, true, 1), (87, true, 7), (90, true, 1), (91, true, 7), (93, true, 4), (94, true, 3), (97, true, 1), (98, true, 2), (99, true, 6), (100, true, 6), (101, true, 6), (102, true, 6), (104, true, 12), (105, true, 69), (106, true, 5), (108, false, 45), (109, false, 6), (110, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse62_subset r hr


end ProofLab.Erdos1011N41
