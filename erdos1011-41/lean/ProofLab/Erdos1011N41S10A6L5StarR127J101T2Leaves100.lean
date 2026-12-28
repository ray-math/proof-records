import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse100

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf200 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse100)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 30), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (9, true, 4), (12, true, 4), (13, true, 2), (17, true, 4), (18, true, 4), (22, true, 2), (23, true, 2), (24, true, 4), (26, true, 4), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 76), (35, true, 10), (37, true, 4), (38, true, 90), (39, true, 2), (40, true, 22), (41, true, 26), (45, true, 4), (48, true, 4), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 6), (54, true, 4), (57, true, 4), (58, true, 4), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 6), (64, true, 8), (67, true, 2), (68, true, 4), (69, true, 4), (70, true, 4), (72, true, 4), (74, true, 4), (75, true, 2), (76, true, 2), (77, true, 6), (78, true, 2), (79, true, 2), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 1), (84, true, 1), (85, true, 4), (86, true, 80), (87, true, 4), (88, true, 12), (89, true, 4), (92, false, 76), (93, false, 10), (95, true, 94), (96, false, 2), (99, false, 4), (100, true, 22), (102, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse100_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf201 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse100)
    (cert := [(0, true, 4), (1, true, 2), (5, true, 4), (6, true, 34), (8, true, 2), (10, true, 2), (11, true, 2), (14, true, 4), (15, true, 4), (16, true, 34), (17, true, 2), (19, true, 2), (20, true, 4), (21, true, 2), (23, true, 2), (24, true, 4), (25, true, 4), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 46), (35, true, 44), (36, true, 2), (37, true, 4), (38, true, 94), (39, true, 2), (40, true, 34), (42, true, 30), (43, true, 26), (44, true, 4), (46, true, 30), (47, true, 4), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 6), (55, true, 4), (56, true, 4), (58, true, 4), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 6), (65, true, 4), (66, true, 4), (67, true, 2), (68, true, 8), (71, true, 4), (73, true, 4), (74, true, 4), (75, true, 2), (76, true, 2), (77, true, 6), (78, true, 2), (79, true, 2), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 1), (84, true, 1), (85, true, 2), (86, true, 50), (87, true, 4), (88, true, 46), (89, true, 4), (90, true, 4), (92, false, 46), (93, false, 44), (95, true, 98), (96, false, 2), (97, true, 2), (99, false, 4), (100, true, 34), (101, false, 30), (102, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse100_subset r hr


end ProofLab.Erdos1011N41
