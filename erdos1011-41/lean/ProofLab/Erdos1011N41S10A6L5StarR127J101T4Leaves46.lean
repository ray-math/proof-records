import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse46)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (5, true, 4), (6, true, 4), (8, true, 28), (10, true, 2), (11, true, 4), (13, true, 4), (14, true, 2), (15, true, 4), (16, true, 2), (17, true, 6), (19, true, 6), (20, true, 2), (21, true, 4), (22, true, 4), (23, true, 2), (25, true, 6), (27, true, 6), (29, true, 6), (32, true, 12), (33, true, 32), (34, true, 24), (35, true, 24), (36, true, 104), (39, true, 4), (40, true, 24), (41, true, 6), (43, true, 4), (44, true, 2), (46, true, 4), (47, true, 2), (49, true, 6), (50, true, 4), (51, true, 84), (52, true, 42), (53, true, 6), (56, true, 6), (59, true, 6), (60, true, 6), (61, true, 12), (63, true, 4), (64, true, 2), (65, true, 4), (66, true, 2), (68, true, 6), (69, true, 6), (71, true, 42), (72, true, 146), (73, true, 42), (74, true, 6), (77, true, 6), (78, true, 6), (79, true, 12), (82, true, 12), (84, true, 6), (86, true, 12), (88, true, 6), (90, true, 12), (92, true, 2), (93, true, 4), (94, true, 6), (96, true, 6), (97, true, 12), (99, true, 38), (101, true, 6), (102, true, 6), (103, true, 12), (106, true, 6), (107, true, 12), (108, true, 3), (111, true, 108), (112, true, 36), (113, true, 4), (114, true, 4), (115, true, 4), (116, false, 12), (117, false, 32), (122, true, 230), (123, false, 38), (124, false, 24), (125, false, 24), (126, false, 104), (127, true, 28), (128, true, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse46)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (7, true, 18), (8, true, 18), (9, true, 6), (11, true, 6), (12, true, 30), (13, true, 2), (15, true, 2), (17, true, 6), (18, true, 6), (20, true, 6), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 2), (31, true, 6), (34, true, 12), (35, true, 12), (37, true, 6), (38, true, 78), (42, true, 2), (45, true, 6), (48, true, 6), (49, true, 6), (54, true, 2), (55, true, 30), (57, true, 2), (58, true, 2), (60, true, 2), (62, true, 8), (63, true, 6), (65, true, 6), (67, true, 6), (70, true, 2), (71, true, 6), (72, true, 114), (73, true, 6), (75, true, 2), (76, true, 2), (78, true, 2), (80, true, 8), (81, true, 6), (83, true, 6), (85, true, 2), (87, true, 12), (89, true, 6), (90, true, 12), (91, true, 6), (95, true, 2), (96, true, 2), (98, true, 8), (100, true, 2), (102, true, 2), (104, true, 8), (105, true, 2), (107, true, 8), (109, true, 2), (110, true, 1), (111, true, 6), (112, true, 6), (113, true, 78), (114, true, 6), (115, true, 6), (116, false, 8), (119, false, 78), (122, true, 126), (124, false, 12), (125, false, 12), (126, true, 6), (128, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse46_subset r hr


end ProofLab.Erdos1011N41
