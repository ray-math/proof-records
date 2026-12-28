import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse85

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf170 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse85)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (6, true, 8), (7, true, 17), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 32), (15, true, 8), (16, true, 8), (18, true, 8), (19, true, 17), (20, true, 17), (21, true, 6), (22, true, 17), (23, true, 12), (24, true, 11), (25, true, 8), (26, true, 32), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 8), (33, true, 32), (36, true, 24), (37, true, 488), (40, true, 40), (41, true, 40), (43, true, 40), (45, true, 17), (46, true, 23), (47, true, 5), (48, true, 17), (49, true, 18), (50, true, 24), (51, true, 8), (52, true, 8), (53, true, 24), (55, true, 80), (56, true, 80), (57, true, 9), (59, true, 49), (60, true, 8), (61, true, 32), (63, true, 40), (65, true, 40), (67, true, 40), (69, true, 40), (70, true, 20), (73, true, 8), (74, true, 8), (75, true, 32), (77, true, 32), (81, false, 24), (82, false, 40), (85, false, 64), (88, false, 80), (90, false, 488)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse85_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf171 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse85)
    (cert := [(3, true, 2), (4, true, 26), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 4), (16, true, 2), (17, true, 2), (19, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 4), (28, true, 2), (30, true, 2), (32, true, 2), (33, true, 62), (34, true, 54), (35, true, 4), (36, true, 2), (38, true, 12), (39, true, 28), (41, true, 6), (42, true, 6), (44, true, 2), (45, true, 4), (48, true, 2), (49, true, 4), (50, true, 2), (51, true, 6), (54, true, 12), (56, true, 12), (58, true, 6), (60, true, 2), (61, true, 4), (62, true, 6), (64, true, 6), (66, true, 6), (68, true, 6), (70, true, 3), (71, true, 2), (72, true, 56), (73, true, 2), (74, true, 4), (75, true, 4), (76, true, 2), (77, true, 62), (78, false, 54), (79, false, 4), (81, false, 2), (82, false, 6), (85, false, 8), (88, false, 12), (90, true, 12), (92, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse85_subset r hr


end ProofLab.Erdos1011N41
