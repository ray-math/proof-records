import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse162

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf324 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse162)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 10), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 4), (18, true, 2), (19, true, 4), (20, true, 4), (21, true, 2), (23, true, 10), (24, true, 10), (27, true, 10), (28, true, 4), (29, true, 4), (30, true, 2), (31, true, 10), (34, true, 20), (36, true, 64), (37, true, 196), (38, true, 134), (39, true, 200), (40, true, 4), (41, true, 1), (42, true, 10), (45, true, 10), (46, true, 66), (51, true, 10), (52, true, 10), (54, true, 10), (55, true, 10), (57, true, 10), (58, true, 20), (60, true, 4), (61, true, 6), (63, true, 3), (64, true, 7), (65, true, 9), (66, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 20), (74, true, 20), (76, true, 10), (77, true, 20), (80, true, 10), (81, true, 4), (82, true, 3), (83, true, 13), (84, true, 10), (86, true, 10), (87, true, 20), (89, true, 10), (90, true, 10), (92, true, 20), (93, true, 10), (94, true, 20), (96, true, 20), (97, true, 5), (98, true, 200), (99, true, 68), (100, true, 4), (101, true, 4), (104, false, 196), (105, true, 334), (106, false, 64), (107, false, 10), (109, true, 5), (113, false, 10), (115, false, 19), (116, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse162_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf325 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse162)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (17, true, 2), (20, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 42), (37, true, 10), (39, true, 12), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (47, true, 2), (48, true, 52), (49, true, 2), (50, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 4), (60, true, 2), (62, true, 8), (64, true, 2), (67, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (73, true, 4), (75, true, 4), (76, true, 2), (78, true, 4), (79, true, 2), (82, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (88, true, 4), (89, true, 2), (91, true, 2), (92, true, 4), (93, true, 2), (95, true, 4), (96, true, 4), (97, true, 1), (98, true, 12), (99, true, 44), (100, true, 2), (101, true, 2), (102, true, 2), (104, false, 10), (105, true, 12), (106, false, 42), (107, false, 2), (109, true, 4), (113, false, 2), (115, false, 2), (116, true, 56), (117, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse162_subset r hr


end ProofLab.Erdos1011N41
