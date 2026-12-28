import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse266

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf532 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse266)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (10, true, 2), (11, true, 2), (14, true, 8), (15, true, 8), (17, true, 8), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 6), (28, true, 8), (30, true, 62), (31, true, 32), (32, true, 2), (33, true, 8), (37, true, 8), (38, true, 24), (41, true, 2), (42, true, 2), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 70), (49, true, 8), (50, true, 2), (52, true, 10), (54, true, 8), (56, true, 8), (57, true, 8), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 10), (66, true, 8), (67, true, 8), (69, true, 2), (70, true, 8), (71, true, 8), (73, true, 8), (75, true, 16), (77, true, 8), (79, true, 2), (80, true, 2), (81, true, 10), (84, true, 2), (85, true, 2), (86, true, 10), (88, true, 2), (89, true, 8), (90, true, 2), (92, true, 10), (94, true, 1), (95, true, 3), (96, true, 8), (98, true, 8), (99, true, 70), (100, true, 8), (103, false, 62), (106, true, 116), (108, true, 8), (109, true, 32), (111, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse266_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf533 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse266)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 2), (12, true, 2), (13, true, 4), (15, true, 4), (16, true, 2), (18, true, 4), (19, true, 2), (26, true, 2), (27, true, 4), (28, true, 4), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 4), (35, true, 4), (36, true, 2), (39, true, 4), (40, true, 2), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 6), (49, true, 4), (51, true, 4), (52, true, 2), (53, true, 90), (55, true, 6), (56, true, 6), (58, true, 6), (63, true, 4), (65, true, 2), (68, true, 12), (72, true, 12), (74, true, 6), (76, true, 12), (78, true, 6), (82, true, 2), (83, true, 4), (87, true, 6), (91, true, 6), (93, true, 6), (95, true, 3), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 2), (100, true, 4), (103, false, 2), (106, true, 30), (108, true, 6), (109, true, 2), (112, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse266_subset r hr


end ProofLab.Erdos1011N41
