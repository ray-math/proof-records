import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse21)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 4), (7, true, 8), (8, true, 60), (9, true, 6), (10, true, 60), (11, true, 8), (12, true, 4), (13, true, 8), (14, true, 8), (15, true, 116), (16, true, 16), (17, true, 8), (18, true, 2), (20, true, 2), (22, true, 8), (23, true, 4), (24, true, 8), (25, true, 4), (26, true, 4), (27, true, 8), (28, true, 2), (29, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 8), (39, true, 52), (44, true, 56), (45, true, 156), (46, true, 72), (47, true, 282), (48, true, 2), (49, true, 8), (50, true, 4), (51, true, 12), (52, true, 12), (53, true, 8), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 14), (60, true, 12), (61, true, 12), (63, true, 12), (64, true, 2), (65, true, 118), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 14), (72, true, 24), (73, true, 2), (75, true, 24), (77, true, 12), (79, true, 24), (80, true, 12), (82, true, 2), (83, true, 2), (84, true, 14), (85, true, 2), (86, true, 2), (87, true, 14), (88, true, 2), (89, true, 14), (90, true, 1), (91, true, 5), (92, true, 4), (93, true, 8), (94, true, 8), (95, true, 156), (96, true, 8), (97, true, 24), (98, false, 14), (101, false, 156), (103, false, 24), (104, true, 354), (105, false, 118), (106, false, 8), (108, false, 56), (109, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse21)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 20), (4, true, 4), (5, true, 36), (6, true, 20), (7, true, 4), (11, true, 4), (13, true, 4), (14, true, 4), (16, true, 20), (17, true, 4), (19, true, 2), (21, true, 2), (23, true, 4), (24, true, 4), (26, true, 4), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (37, true, 6), (38, true, 82), (40, true, 20), (41, true, 20), (42, true, 118), (43, true, 16), (44, true, 16), (46, true, 36), (47, true, 12), (48, true, 2), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 16), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 6), (60, true, 4), (61, true, 4), (62, true, 4), (64, true, 2), (65, true, 8), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 6), (71, true, 4), (72, true, 4), (73, true, 2), (74, true, 8), (76, true, 4), (78, true, 8), (81, true, 4), (82, true, 2), (83, true, 2), (84, true, 6), (85, true, 2), (86, true, 2), (87, true, 6), (88, true, 2), (89, true, 6), (90, true, 1), (91, true, 1), (92, true, 4), (93, true, 4), (94, true, 86), (96, true, 4), (97, true, 24), (98, false, 6), (99, false, 82), (103, false, 24), (104, true, 48), (105, false, 8), (106, false, 16), (107, false, 16), (108, false, 16), (109, true, 158)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse21_subset r hr


end ProofLab.Erdos1011N41
