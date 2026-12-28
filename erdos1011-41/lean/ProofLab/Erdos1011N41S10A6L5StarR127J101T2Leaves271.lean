import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse271

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf542 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse271)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 10), (15, true, 6), (16, true, 12), (17, true, 4), (18, true, 10), (19, true, 12), (20, true, 2), (21, true, 12), (22, true, 8), (23, true, 10), (25, true, 12), (26, true, 10), (27, true, 6), (28, true, 12), (29, true, 4), (30, true, 2), (31, true, 12), (32, true, 8), (33, true, 10), (34, true, 12), (36, true, 12), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 22), (42, true, 12), (43, true, 10), (44, true, 326), (47, true, 22), (49, true, 22), (51, true, 22), (52, true, 2), (54, true, 12), (55, true, 8), (57, true, 44), (58, true, 44), (60, true, 22), (63, true, 44), (64, true, 12), (65, true, 10), (67, true, 22), (69, true, 22), (71, true, 22), (73, true, 22), (74, true, 11), (76, true, 12), (77, true, 22), (78, true, 12), (79, true, 12), (82, false, 10), (85, true, 82), (88, false, 326)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse271_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf543 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse271)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 14), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (18, true, 2), (21, true, 2), (24, true, 2), (26, true, 22), (27, true, 2), (31, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 24), (43, true, 2), (45, true, 10), (46, true, 12), (48, true, 2), (50, true, 2), (53, true, 2), (56, true, 4), (58, true, 4), (59, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (66, true, 2), (68, true, 2), (70, true, 2), (72, true, 2), (74, true, 1), (75, true, 2), (76, true, 2), (77, true, 24), (78, true, 2), (82, false, 22), (85, true, 34), (88, true, 10), (89, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse271_subset r hr


end ProofLab.Erdos1011N41
