import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse268

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf536 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse268)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (21, true, 4), (24, true, 2), (25, true, 22), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 42), (30, true, 2), (31, true, 2), (32, true, 22), (33, true, 1), (34, true, 20), (36, true, 1), (37, true, 2), (38, true, 1), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (53, true, 2), (54, true, 1), (55, true, 2), (57, true, 2), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 2), (62, true, 2), (65, true, 4), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 2), (71, true, 4), (72, true, 4), (73, true, 1), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (81, true, 4), (82, true, 26), (83, false, 42), (84, true, 2), (86, true, 24), (88, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse268_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf537 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse268)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 10), (7, true, 12), (9, true, 2), (10, true, 2), (11, true, 6), (12, true, 6), (13, true, 6), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 8), (23, true, 6), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 100), (30, true, 2), (31, true, 12), (32, true, 12), (33, true, 6), (35, true, 12), (36, true, 6), (37, true, 12), (38, true, 6), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 14), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 14), (53, true, 12), (54, true, 6), (56, true, 2), (57, true, 12), (58, true, 6), (59, true, 12), (60, true, 6), (61, true, 2), (63, true, 2), (64, true, 10), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 14), (70, true, 2), (71, true, 14), (72, true, 14), (73, true, 1), (74, true, 5), (75, true, 12), (76, true, 12), (77, true, 12), (78, true, 12), (79, true, 12), (81, true, 24), (82, true, 36), (83, false, 100), (84, true, 12), (86, true, 24), (88, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse268_subset r hr


end ProofLab.Erdos1011N41
