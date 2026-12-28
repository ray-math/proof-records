import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse55

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf110 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse55)
    (cert := [(0, true, 33), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (10, true, 8), (12, true, 8), (13, true, 8), (15, true, 5), (17, true, 5), (18, true, 4), (19, true, 4), (21, true, 4), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 5), (27, true, 5), (29, true, 2), (30, true, 3), (31, true, 8), (33, true, 2), (34, true, 3), (35, true, 33), (36, true, 33), (37, true, 25), (38, true, 8), (39, true, 8), (40, true, 139), (43, true, 5), (44, true, 4), (45, true, 4), (46, true, 4), (48, true, 5), (50, true, 5), (52, true, 5), (54, true, 5), (56, true, 13), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 5), (62, true, 5), (64, true, 5), (66, true, 5), (68, true, 13), (69, true, 4), (70, true, 4), (72, true, 4), (73, true, 5), (75, true, 4), (76, true, 8), (78, true, 8), (79, true, 4), (83, true, 5), (85, true, 5), (86, true, 13), (88, true, 5), (90, true, 5), (92, true, 13), (95, true, 5), (97, true, 13), (100, true, 13), (102, true, 1), (103, true, 3), (105, true, 33), (106, true, 8), (107, true, 33), (108, true, 8), (109, true, 8), (110, true, 66), (111, true, 16), (112, false, 25), (113, false, 139)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse55_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf111 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse55)
    (cert := [(0, true, 408), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (7, true, 48), (8, true, 48), (9, true, 44), (11, true, 48), (14, true, 8), (16, true, 8), (18, true, 27), (20, true, 27), (21, true, 27), (22, true, 8), (25, true, 8), (26, true, 8), (28, true, 8), (31, true, 40), (32, true, 16), (35, true, 408), (36, true, 408), (37, true, 360), (38, true, 48), (39, true, 48), (41, true, 48), (42, true, 8), (44, true, 27), (45, true, 27), (46, true, 21), (47, true, 6), (48, true, 8), (49, true, 8), (51, true, 8), (53, true, 8), (55, true, 56), (57, true, 27), (58, true, 27), (59, true, 27), (60, true, 8), (61, true, 8), (63, true, 8), (65, true, 8), (67, true, 56), (69, true, 18), (70, true, 21), (71, true, 21), (72, true, 15), (73, true, 8), (74, true, 21), (75, true, 21), (76, true, 33), (77, true, 6), (78, true, 48), (79, true, 18), (80, true, 9), (81, true, 3), (82, true, 3), (83, true, 8), (84, true, 8), (86, true, 56), (87, true, 8), (89, true, 8), (91, true, 56), (93, true, 4), (94, true, 4), (96, true, 56), (98, true, 16), (99, true, 40), (101, true, 3), (103, true, 8), (104, true, 13), (105, true, 408), (107, true, 408), (108, true, 48), (109, true, 48), (110, true, 816), (111, true, 96), (112, false, 360), (113, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse55_subset r hr


end ProofLab.Erdos1011N41
