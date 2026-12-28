import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse163

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf326 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse163)
    (cert := [(0, true, 126), (1, true, 126), (3, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 72), (9, true, 126), (11, true, 54), (12, true, 54), (13, true, 14), (14, true, 112), (17, true, 126), (18, true, 126), (20, true, 54), (21, true, 54), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 54), (27, true, 54), (28, true, 126), (31, true, 1512), (32, true, 270), (34, true, 396), (35, true, 126), (36, true, 54), (37, true, 126), (39, true, 126), (40, true, 1638), (42, true, 126), (45, true, 54), (46, true, 54), (48, true, 54), (49, true, 54), (51, true, 180), (52, true, 28), (53, true, 98), (54, true, 126), (55, true, 126), (59, true, 54), (60, true, 54), (61, true, 54), (62, true, 54), (64, true, 180), (67, true, 42), (68, true, 140), (69, true, 70), (70, true, 54), (71, true, 140), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 70), (76, true, 14), (77, true, 140), (80, true, 126), (81, true, 126), (83, true, 54), (84, true, 54), (86, true, 180), (87, true, 54), (90, true, 54), (91, true, 180), (92, true, 54), (94, true, 180), (95, true, 180), (96, true, 27), (98, true, 36), (99, true, 396), (100, true, 1638), (101, true, 126), (102, true, 126), (105, false, 270), (106, true, 396), (107, false, 1512), (108, false, 126), (110, true, 126), (114, false, 126), (116, false, 126), (117, true, 1764), (118, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse163_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf327 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse163)
    (cert := [(1, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 5), (12, true, 5), (15, true, 8), (16, true, 8), (18, true, 8), (19, true, 5), (22, true, 5), (24, true, 3), (25, true, 2), (26, true, 5), (27, true, 3), (28, true, 3), (29, true, 6), (30, true, 1), (31, true, 56), (32, true, 92), (33, true, 64), (34, true, 100), (35, true, 8), (36, true, 5), (38, true, 8), (41, true, 8), (43, true, 16), (44, true, 5), (46, true, 5), (47, true, 5), (49, true, 5), (50, true, 13), (53, true, 8), (56, true, 8), (57, true, 8), (58, true, 24), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 13), (65, true, 8), (66, true, 8), (70, true, 5), (74, true, 16), (78, true, 8), (79, true, 16), (82, true, 5), (84, true, 5), (85, true, 13), (87, true, 5), (88, true, 3), (89, true, 2), (91, true, 13), (92, true, 5), (93, true, 13), (95, true, 13), (96, true, 1), (97, true, 3), (99, true, 100), (100, true, 64), (101, true, 8), (102, true, 8), (103, true, 8), (105, false, 92), (106, true, 164), (107, false, 56), (108, false, 8), (110, true, 8), (114, false, 24), (116, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse163_subset r hr


end ProofLab.Erdos1011N41
