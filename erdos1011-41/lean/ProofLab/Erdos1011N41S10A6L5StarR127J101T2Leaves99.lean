import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse99

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse99)
    (cert := [(0, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 5), (11, true, 1), (12, true, 9), (13, true, 1), (16, true, 1), (17, true, 1), (18, true, 2), (21, true, 2), (22, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 2), (30, true, 2), (31, true, 2), (34, true, 4), (35, true, 15), (36, true, 40), (37, true, 8), (38, true, 8), (41, true, 2), (43, true, 1), (44, true, 1), (46, true, 2), (48, true, 2), (50, true, 12), (51, true, 2), (52, true, 12), (53, true, 83), (54, true, 12), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (60, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (67, true, 12), (68, true, 12), (69, true, 11), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (76, true, 4), (77, true, 4), (79, true, 2), (80, true, 1), (81, true, 3), (84, true, 2), (86, true, 4), (88, true, 1), (89, true, 1), (90, true, 2), (91, true, 2), (92, true, 4), (94, true, 2), (95, true, 2), (96, true, 4), (98, true, 11), (99, true, 4), (101, true, 4), (103, true, 1), (105, true, 1), (106, true, 15), (107, true, 41), (108, true, 12), (110, false, 15), (111, false, 40), (112, false, 8), (114, false, 13), (115, false, 8), (116, true, 12), (117, true, 107), (118, true, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse99_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf199 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse99)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (5, true, 8), (6, true, 1), (7, true, 8), (8, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (19, true, 9), (20, true, 3), (21, true, 4), (22, true, 9), (23, true, 2), (24, true, 5), (25, true, 8), (26, true, 8), (32, true, 8), (33, true, 8), (39, true, 8), (40, true, 8), (42, true, 264), (45, true, 16), (47, true, 16), (49, true, 16), (59, true, 16), (60, true, 6), (61, true, 9), (62, true, 1), (63, true, 7), (64, true, 9), (65, true, 8), (66, true, 8), (74, true, 8), (75, true, 8), (78, true, 32), (82, true, 32), (83, true, 1), (85, true, 17), (87, true, 32), (93, true, 16), (97, true, 16), (100, true, 16), (102, true, 16), (104, true, 8), (105, true, 8), (107, true, 8), (108, true, 8), (113, true, 16), (117, false, 16), (118, false, 264)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse99_subset r hr


end ProofLab.Erdos1011N41
