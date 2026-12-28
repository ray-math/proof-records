import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse48

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse48)
    (cert := [(1, true, 6), (2, true, 6), (4, true, 6), (7, true, 6), (8, true, 6), (10, true, 60), (12, true, 6), (13, true, 6), (14, true, 5), (16, true, 1), (17, true, 4), (19, true, 12), (21, true, 12), (22, true, 6), (23, true, 6), (24, true, 2), (26, true, 2), (27, true, 1), (29, true, 5), (32, true, 5), (34, true, 5), (35, true, 1), (36, true, 16), (37, true, 129), (38, true, 54), (39, true, 54), (42, true, 6), (44, true, 6), (45, true, 54), (46, true, 243), (47, true, 5), (48, true, 12), (49, true, 12), (51, true, 12), (52, true, 5), (53, true, 5), (54, true, 4), (55, true, 1), (56, true, 5), (57, true, 17), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (63, true, 12), (64, true, 5), (65, true, 48), (66, true, 48), (67, true, 48), (68, true, 5), (69, true, 5), (70, true, 5), (71, true, 17), (72, true, 6), (73, true, 18), (75, true, 5), (76, true, 6), (77, true, 6), (78, true, 12), (80, true, 12), (82, true, 24), (84, true, 12), (87, true, 5), (88, true, 5), (89, true, 17), (90, true, 42), (92, true, 5), (93, true, 5), (94, true, 17), (96, true, 5), (97, true, 17), (99, true, 5), (100, true, 1), (101, true, 6), (102, true, 135), (103, true, 6), (104, true, 6), (105, true, 6), (106, false, 17), (107, false, 129), (112, true, 144), (113, false, 42), (114, false, 54), (115, false, 54), (116, true, 6), (117, true, 60), (118, true, 243)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse48)
    (cert := [(0, true, 48), (1, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (8, true, 48), (9, true, 48), (10, true, 48), (11, true, 48), (13, true, 48), (15, true, 26), (16, true, 4), (17, true, 22), (18, true, 48), (20, true, 48), (22, true, 48), (25, true, 14), (27, true, 12), (28, true, 26), (30, true, 22), (31, true, 4), (33, true, 26), (35, true, 48), (36, true, 26), (40, true, 144), (41, true, 48), (43, true, 678), (47, true, 26), (48, true, 48), (49, true, 48), (50, true, 96), (52, true, 26), (53, true, 26), (54, true, 26), (56, true, 26), (57, true, 74), (58, true, 48), (60, true, 48), (62, true, 48), (64, true, 26), (65, true, 120), (66, true, 798), (67, true, 120), (68, true, 26), (69, true, 26), (70, true, 26), (71, true, 74), (74, true, 96), (75, true, 26), (77, true, 96), (79, true, 24), (80, true, 24), (81, true, 96), (83, true, 48), (85, true, 4), (86, true, 22), (88, true, 26), (89, true, 74), (90, true, 72), (91, true, 26), (93, true, 26), (94, true, 74), (95, true, 6), (96, true, 20), (97, true, 74), (98, true, 13), (100, true, 11), (101, true, 48), (102, true, 48), (103, true, 678), (104, true, 48), (106, false, 74), (109, false, 678), (112, true, 1038), (113, false, 72), (115, true, 192), (117, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse48_subset r hr


end ProofLab.Erdos1011N41
