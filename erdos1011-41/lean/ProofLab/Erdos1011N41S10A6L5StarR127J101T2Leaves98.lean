import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse98

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf196 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse98)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (7, true, 20), (9, true, 20), (10, true, 230), (11, true, 30), (12, true, 20), (15, true, 50), (16, true, 20), (17, true, 10), (19, true, 20), (20, true, 24), (21, true, 22), (22, true, 4), (23, true, 20), (24, true, 20), (25, true, 10), (26, true, 20), (27, true, 20), (28, true, 10), (29, true, 20), (31, true, 20), (32, true, 10), (35, true, 50), (38, true, 50), (40, true, 50), (42, true, 100), (43, true, 580), (44, true, 680), (45, true, 210), (46, true, 210), (47, true, 2000), (49, true, 50), (52, true, 50), (53, true, 30), (54, true, 20), (55, true, 50), (56, true, 20), (57, true, 20), (58, true, 150), (59, true, 50), (60, true, 300), (64, true, 50), (66, true, 50), (67, true, 50), (68, true, 100), (70, true, 2), (71, true, 24), (72, true, 24), (73, true, 50), (74, true, 50), (76, true, 50), (77, true, 50), (79, true, 50), (80, true, 50), (81, true, 100), (82, true, 4), (83, true, 104), (86, true, 50), (87, true, 100), (89, true, 50), (91, true, 100), (92, true, 20), (93, true, 30), (94, true, 50), (95, true, 50), (96, true, 100), (97, true, 50), (98, true, 50), (99, true, 100), (101, true, 100), (102, true, 100), (103, true, 25), (105, true, 580), (106, true, 20), (107, true, 700), (108, true, 20), (109, true, 20), (111, false, 580), (112, false, 680), (113, false, 210), (114, true, 2000), (115, false, 50), (116, false, 210), (117, true, 190), (118, false, 300)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse98_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf197 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse98)
    (cert := [(0, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 4), (9, true, 1), (10, true, 9), (11, true, 1), (13, true, 1), (14, true, 1), (18, true, 2), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (26, true, 1), (27, true, 1), (30, true, 1), (33, true, 1), (34, true, 1), (36, true, 1), (37, true, 2), (39, true, 2), (41, true, 4), (43, true, 15), (44, true, 39), (45, true, 8), (46, true, 8), (48, true, 2), (50, true, 1), (51, true, 1), (53, true, 2), (55, true, 2), (56, true, 1), (57, true, 11), (59, true, 2), (61, true, 1), (62, true, 71), (63, true, 1), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 4), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 10), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 4), (84, true, 4), (85, true, 2), (88, true, 4), (89, true, 1), (90, true, 1), (91, true, 4), (92, true, 1), (93, true, 1), (94, true, 2), (95, true, 2), (96, true, 4), (97, true, 2), (98, true, 2), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 1), (104, true, 1), (105, true, 15), (107, true, 40), (108, true, 1), (111, false, 15), (112, false, 39), (113, false, 8), (115, false, 2), (116, false, 8), (117, true, 12), (118, true, 73), (119, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse98_subset r hr


end ProofLab.Erdos1011N41
