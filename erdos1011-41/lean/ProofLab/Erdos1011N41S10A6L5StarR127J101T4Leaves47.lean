import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse47

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse47)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (8, true, 4), (9, true, 1), (11, true, 4), (12, true, 4), (13, true, 4), (15, true, 2), (18, true, 4), (19, true, 6), (21, true, 6), (24, true, 6), (26, true, 3), (27, true, 3), (28, true, 4), (29, true, 26), (33, true, 4), (34, true, 2), (36, true, 4), (37, true, 2), (39, true, 4), (40, true, 2), (42, true, 75), (43, true, 101), (44, true, 75), (45, true, 6), (46, true, 4), (47, true, 2), (48, true, 4), (49, true, 2), (50, true, 4), (51, true, 2), (52, true, 75), (54, true, 75), (55, true, 6), (57, true, 12), (59, true, 12), (61, true, 6), (63, true, 12), (65, true, 4), (66, true, 2), (68, true, 6), (69, true, 71), (71, true, 6), (72, true, 6), (73, true, 3), (74, true, 4), (75, true, 4), (76, true, 26), (77, true, 4), (78, true, 4), (79, false, 6), (82, false, 26), (85, true, 150), (86, false, 71), (89, true, 4), (91, true, 251)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse47_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse47)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (6, true, 2), (7, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 78), (18, true, 70), (19, true, 6), (20, true, 4), (21, true, 2), (22, true, 4), (23, true, 2), (25, true, 2), (27, true, 4), (28, true, 4), (29, true, 24), (30, true, 4), (31, true, 2), (32, true, 154), (35, true, 6), (38, true, 6), (41, true, 6), (45, true, 6), (46, true, 4), (47, true, 2), (48, true, 4), (49, true, 2), (50, true, 2), (51, true, 4), (52, true, 78), (53, true, 256), (54, true, 78), (56, true, 6), (58, true, 12), (60, true, 12), (62, true, 6), (64, true, 12), (67, true, 6), (68, true, 6), (69, true, 74), (70, true, 2), (71, true, 4), (72, true, 6), (73, true, 3), (74, true, 4), (75, true, 4), (76, true, 28), (77, true, 158), (78, true, 4), (79, false, 6), (82, false, 24), (85, true, 412), (86, false, 74), (89, true, 4), (90, true, 6), (91, false, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse47_subset r hr


end ProofLab.Erdos1011N41
