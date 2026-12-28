import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse141

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf282 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse141)
    (cert := [(0, true, 18), (1, true, 4), (2, true, 4), (4, true, 4), (5, true, 14), (6, true, 18), (7, true, 18), (8, true, 14), (9, true, 18), (10, true, 4), (11, true, 14), (12, true, 18), (13, true, 18), (14, true, 18), (16, true, 2), (17, true, 18), (18, true, 2), (21, true, 18), (23, true, 18), (24, true, 18), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (35, true, 6), (36, true, 14), (37, true, 116), (38, true, 134), (39, true, 18), (40, true, 18), (41, true, 2), (44, true, 18), (46, true, 18), (48, true, 18), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 20), (55, true, 18), (56, true, 18), (57, true, 18), (58, true, 124), (59, true, 18), (60, true, 18), (61, true, 18), (62, true, 18), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 20), (68, true, 106), (74, true, 36), (75, true, 2), (78, true, 36), (79, true, 16), (80, true, 2), (83, true, 36), (84, true, 18), (86, true, 2), (87, true, 2), (88, true, 20), (90, true, 2), (91, true, 2), (92, true, 20), (93, true, 20), (94, true, 1), (95, true, 8), (97, true, 14), (98, true, 18), (99, true, 134), (100, true, 18), (101, true, 14), (102, true, 18), (103, false, 116), (106, true, 134), (107, true, 36), (109, false, 20), (110, false, 2), (111, false, 18), (112, true, 142), (113, true, 54), (114, false, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse141_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf283 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse141)
    (cert := [(1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 1), (22, true, 1), (25, true, 1), (26, true, 2), (28, true, 2), (30, true, 2), (33, true, 2), (34, true, 4), (37, true, 38), (38, true, 40), (39, true, 16), (40, true, 2), (41, true, 2), (42, true, 14), (43, true, 1), (45, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 4), (55, true, 1), (56, true, 1), (59, true, 1), (60, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (69, true, 2), (70, true, 16), (71, true, 2), (72, true, 1), (73, true, 2), (75, true, 2), (76, true, 2), (77, true, 1), (81, true, 1), (82, true, 2), (85, true, 2), (87, true, 2), (88, true, 4), (89, true, 2), (91, true, 2), (92, true, 4), (93, true, 4), (96, true, 1), (98, true, 2), (99, true, 40), (100, true, 2), (101, true, 2), (102, true, 2), (103, false, 38), (106, true, 40), (107, true, 18), (109, false, 4), (110, false, 2), (111, false, 2), (113, true, 2), (114, true, 20), (115, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse141_subset r hr


end ProofLab.Erdos1011N41
