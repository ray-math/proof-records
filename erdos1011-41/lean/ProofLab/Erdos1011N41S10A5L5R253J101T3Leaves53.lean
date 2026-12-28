import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse53

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf106 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse53)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 13), (26, true, 1), (27, true, 10), (30, true, 1), (31, true, 1), (32, true, 1), (34, true, 1), (36, true, 3), (37, true, 1), (38, true, 2), (39, true, 2), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 3), (52, true, 1), (53, true, 1), (55, true, 1), (58, true, 3), (59, true, 1), (60, true, 3), (63, true, 3), (64, true, 3), (65, true, 1), (66, true, 2), (67, true, 1), (68, true, 1), (70, true, 2), (71, true, 2), (72, true, 1), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, false, 13), (78, true, 4), (79, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse53_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf107 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse53)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 4), (9, true, 9), (10, true, 9), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 10), (19, true, 12), (20, true, 9), (21, true, 18), (22, true, 14), (23, true, 9), (24, true, 9), (25, true, 96), (26, true, 4), (28, true, 18), (29, true, 4), (31, true, 4), (32, true, 2), (33, true, 2), (34, true, 4), (35, true, 22), (37, true, 9), (38, true, 18), (39, true, 18), (40, true, 4), (41, true, 9), (42, true, 9), (43, true, 18), (44, true, 9), (45, true, 9), (46, true, 18), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 22), (51, true, 4), (53, true, 4), (54, true, 4), (56, true, 16), (57, true, 6), (59, true, 4), (60, true, 22), (61, true, 12), (62, true, 10), (64, true, 22), (65, true, 9), (66, true, 18), (67, true, 9), (68, true, 4), (69, true, 5), (70, true, 18), (71, true, 18), (72, true, 14), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 14), (77, false, 96), (78, true, 36), (79, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse53_subset r hr


end ProofLab.Erdos1011N41
