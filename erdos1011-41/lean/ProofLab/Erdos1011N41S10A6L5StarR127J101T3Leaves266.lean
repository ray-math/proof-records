import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse266

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf532 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse266)
    (cert := [(0, true, 52), (3, true, 52), (4, true, 52), (5, true, 52), (6, true, 52), (7, true, 52), (8, true, 52), (9, true, 52), (10, true, 52), (11, true, 12), (12, true, 12), (13, true, 39), (16, true, 39), (17, true, 39), (19, true, 12), (20, true, 12), (22, true, 12), (24, true, 12), (25, true, 4), (27, true, 4), (28, true, 28), (29, true, 28), (30, true, 52), (31, true, 52), (32, true, 52), (33, true, 52), (34, true, 492), (35, true, 12), (36, true, 52), (37, true, 26), (38, true, 39), (39, true, 39), (43, true, 12), (44, true, 12), (45, true, 12), (46, true, 12), (47, true, 64), (48, true, 13), (49, true, 26), (51, true, 13), (52, true, 26), (56, true, 12), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 64), (62, true, 13), (64, true, 26), (65, true, 26), (66, true, 26), (67, true, 12), (69, true, 13), (70, true, 39), (71, true, 39), (73, true, 13), (74, true, 13), (76, true, 13), (77, true, 26), (78, true, 52), (80, true, 26), (82, true, 12), (83, true, 12), (87, true, 28), (88, true, 36), (89, true, 12), (90, true, 12), (91, true, 64), (92, true, 12), (93, true, 64), (94, true, 64), (96, true, 13), (97, true, 6), (98, true, 7), (99, true, 52), (100, true, 52), (101, true, 52), (103, true, 52), (106, true, 52), (107, true, 156), (108, false, 492), (109, false, 39), (111, false, 39), (112, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse266_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf533 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse266)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 8), (12, true, 8), (14, true, 26), (15, true, 26), (17, true, 26), (18, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (26, true, 22), (28, true, 2), (29, true, 10), (30, true, 26), (31, true, 26), (32, true, 26), (33, true, 26), (34, true, 276), (35, true, 8), (38, true, 26), (40, true, 26), (41, true, 78), (42, true, 4), (43, true, 4), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 34), (49, true, 26), (50, true, 26), (53, true, 26), (54, true, 104), (55, true, 26), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 34), (63, true, 26), (65, true, 26), (68, true, 8), (72, true, 52), (75, true, 26), (76, true, 52), (79, true, 26), (81, true, 8), (84, true, 8), (85, true, 14), (86, true, 18), (88, true, 2), (89, true, 8), (90, true, 8), (91, true, 34), (92, true, 8), (93, true, 34), (94, true, 34), (95, true, 4), (96, true, 9), (99, true, 26), (101, true, 26), (102, true, 26), (103, true, 26), (104, true, 26), (106, true, 26), (107, true, 78), (108, false, 276), (109, false, 104), (111, true, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse266_subset r hr


end ProofLab.Erdos1011N41
