import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse121

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf242 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse121)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (17, true, 2), (18, true, 2), (20, true, 1), (22, true, 1), (25, true, 1), (26, true, 2), (28, true, 2), (31, true, 2), (32, true, 2), (34, true, 4), (37, true, 2), (38, true, 2), (39, true, 24), (40, true, 2), (41, true, 1), (42, true, 1), (44, true, 1), (45, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 4), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (64, true, 4), (66, true, 1), (69, true, 2), (70, true, 2), (74, true, 1), (75, true, 2), (76, true, 2), (79, true, 1), (80, true, 2), (81, true, 2), (83, true, 4), (86, true, 2), (87, true, 2), (89, true, 4), (92, true, 2), (94, true, 4), (95, true, 4), (97, true, 1), (98, true, 2), (101, true, 2), (102, true, 2), (106, true, 4), (108, false, 24), (109, true, 2), (110, true, 2), (111, true, 2), (112, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse121_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf243 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse121)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 12), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 1), (23, true, 1), (24, true, 1), (27, true, 2), (29, true, 2), (30, true, 2), (33, true, 2), (35, true, 4), (36, true, 10), (37, true, 2), (39, true, 10), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (52, true, 4), (54, true, 1), (55, true, 1), (56, true, 1), (58, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (65, true, 4), (67, true, 2), (68, true, 1), (71, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 2), (82, true, 2), (84, true, 4), (85, true, 2), (88, true, 2), (90, true, 4), (91, true, 2), (93, true, 4), (96, true, 4), (97, true, 1), (99, true, 2), (100, true, 12), (101, true, 2), (102, true, 2), (103, false, 10), (106, true, 2), (108, false, 10), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse121_subset r hr


end ProofLab.Erdos1011N41
