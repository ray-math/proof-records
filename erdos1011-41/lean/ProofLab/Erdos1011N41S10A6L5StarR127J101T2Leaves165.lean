import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse165

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf330 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse165)
    (cert := [(1, true, 26), (4, true, 26), (5, true, 26), (7, true, 26), (8, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 26), (16, true, 26), (17, true, 10), (18, true, 6), (19, true, 16), (22, true, 16), (23, true, 26), (24, true, 26), (25, true, 26), (26, true, 26), (27, true, 52), (29, true, 286), (30, true, 442), (31, true, 416), (32, true, 468), (33, true, 26), (34, true, 26), (35, true, 26), (37, true, 16), (38, true, 26), (40, true, 26), (41, true, 16), (42, true, 26), (43, true, 26), (45, true, 26), (46, true, 26), (47, true, 26), (48, true, 26), (49, true, 52), (51, true, 16), (52, true, 104), (55, true, 16), (56, true, 10), (57, true, 6), (58, true, 26), (59, true, 26), (60, true, 26), (61, true, 26), (62, true, 52), (65, true, 20), (66, true, 22), (67, true, 26), (68, true, 10), (69, true, 10), (71, true, 22), (73, true, 6), (75, true, 42), (76, true, 26), (77, true, 26), (78, true, 52), (80, true, 26), (81, true, 26), (82, true, 52), (83, true, 26), (84, true, 52), (86, true, 52), (87, true, 3), (89, true, 10), (91, true, 468), (92, true, 312), (93, true, 26), (94, true, 26), (95, true, 26), (97, false, 442), (98, true, 884), (99, false, 286), (100, false, 6), (102, true, 52), (106, true, 36), (107, true, 52), (108, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse165_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf331 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse165)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 10), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (17, true, 2), (20, true, 2), (21, true, 2), (28, true, 2), (29, true, 10), (30, true, 12), (32, true, 14), (33, true, 2), (36, true, 10), (38, true, 2), (39, true, 12), (40, true, 8), (41, true, 2), (44, true, 2), (49, true, 2), (50, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (63, true, 2), (64, true, 4), (69, true, 2), (70, true, 2), (72, true, 2), (74, true, 2), (75, true, 2), (79, true, 2), (82, true, 2), (85, true, 2), (86, true, 2), (88, true, 1), (90, true, 2), (91, true, 14), (92, true, 12), (93, true, 2), (94, true, 2), (97, false, 12), (98, true, 14), (99, false, 10), (100, false, 2), (102, true, 2), (107, true, 22), (108, true, 2), (109, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse165_subset r hr


end ProofLab.Erdos1011N41
