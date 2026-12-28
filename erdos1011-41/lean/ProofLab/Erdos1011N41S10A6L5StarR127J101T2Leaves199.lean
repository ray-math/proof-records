import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse199

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf398 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse199)
    (cert := [(1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (17, true, 1), (20, true, 1), (22, true, 1), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (31, true, 4), (33, true, 14), (34, true, 2), (36, true, 38), (38, true, 40), (40, true, 2), (42, true, 1), (43, true, 12), (46, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 1), (63, true, 2), (66, true, 2), (67, true, 2), (68, true, 1), (70, true, 1), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 14), (76, true, 2), (77, true, 4), (78, true, 2), (79, true, 4), (80, true, 4), (81, true, 4), (86, true, 1), (87, true, 40), (88, true, 2), (90, true, 2), (91, true, 2), (93, false, 38), (94, true, 40), (95, true, 16), (96, false, 2), (97, false, 2), (98, false, 2), (99, false, 2), (100, false, 2), (101, true, 20), (104, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse199_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf399 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse199)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 16), (11, true, 14), (14, true, 2), (15, true, 2), (18, true, 14), (19, true, 14), (21, true, 14), (24, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (30, true, 8), (32, true, 8), (34, true, 16), (35, true, 102), (36, true, 86), (37, true, 16), (38, true, 118), (39, true, 16), (40, true, 2), (41, true, 14), (44, true, 16), (45, true, 72), (48, true, 14), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 16), (54, true, 14), (55, true, 14), (57, true, 14), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 16), (64, true, 14), (65, true, 14), (66, true, 2), (67, true, 28), (69, true, 14), (70, true, 14), (71, true, 14), (72, true, 14), (75, true, 60), (76, true, 2), (77, true, 16), (78, true, 2), (79, true, 16), (80, true, 16), (82, true, 4), (83, true, 12), (84, true, 1), (85, true, 6), (87, true, 86), (88, true, 16), (89, true, 16), (90, true, 16), (91, true, 14), (93, false, 86), (94, true, 134), (95, true, 16), (96, false, 4), (97, false, 2), (98, false, 2), (99, false, 2), (100, false, 2), (101, true, 60), (102, true, 102), (103, false, 16), (104, true, 16), (105, false, 86)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse199_subset r hr


end ProofLab.Erdos1011N41
