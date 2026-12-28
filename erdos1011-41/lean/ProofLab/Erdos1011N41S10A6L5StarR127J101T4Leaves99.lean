import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse99

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse99)
    (cert := [(0, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (10, true, 26), (13, true, 26), (15, true, 26), (17, true, 26), (18, true, 2), (19, true, 6), (20, true, 6), (21, true, 2), (22, true, 13), (26, true, 13), (27, true, 13), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (36, true, 26), (37, true, 8), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 26), (42, true, 26), (43, true, 294), (45, true, 8), (47, true, 13), (49, true, 13), (51, true, 13), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 34), (61, true, 13), (62, true, 13), (66, true, 13), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 34), (72, true, 26), (73, true, 13), (74, true, 8), (75, true, 13), (76, true, 13), (77, true, 13), (79, true, 13), (80, true, 26), (84, true, 8), (85, true, 8), (87, true, 12), (88, true, 4), (89, true, 18), (91, true, 8), (92, true, 8), (93, true, 34), (95, true, 8), (99, true, 34), (101, true, 4), (102, true, 9), (103, true, 26), (104, true, 26), (105, true, 26), (106, true, 26), (107, true, 26), (109, false, 34), (111, true, 78), (112, false, 294), (113, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse99_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf199 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse99)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 10), (12, true, 12), (14, true, 4), (16, true, 8), (22, true, 12), (23, true, 6), (24, true, 4), (25, true, 12), (26, true, 10), (27, true, 12), (28, true, 2), (29, true, 8), (34, true, 12), (35, true, 10), (38, true, 12), (39, true, 12), (40, true, 12), (44, true, 12), (46, true, 280), (48, true, 22), (50, true, 22), (52, true, 22), (58, true, 22), (59, true, 6), (60, true, 12), (61, true, 4), (62, true, 2), (63, true, 12), (64, true, 8), (65, true, 10), (66, true, 12), (73, true, 44), (76, true, 44), (78, true, 22), (81, true, 44), (82, true, 12), (83, true, 10), (86, true, 12), (90, true, 10), (94, true, 22), (96, true, 2), (97, true, 12), (98, true, 8), (100, true, 11), (105, true, 12), (106, true, 12), (107, true, 12), (108, true, 12), (109, false, 22), (111, true, 36), (112, true, 12), (114, false, 22), (115, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse99_subset r hr


end ProofLab.Erdos1011N41
