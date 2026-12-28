import ProofLab.Erdos1011N41S10A5L5R239J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t2_sparse6)
    (cert := [(0, true, 62), (1, true, 62), (2, true, 28), (3, true, 34), (4, true, 28), (5, true, 62), (6, true, 62), (8, true, 62), (9, true, 62), (10, true, 40), (11, true, 62), (12, true, 62), (13, true, 62), (16, true, 62), (18, true, 22), (19, true, 22), (22, true, 62), (32, true, 62), (33, true, 62), (34, true, 62), (35, true, 62), (36, true, 12), (37, true, 62), (39, true, 22), (41, true, 22), (42, true, 22), (43, true, 40), (44, true, 62), (45, true, 28), (46, true, 34), (47, true, 62), (48, true, 22), (49, true, 40), (51, true, 8), (53, true, 14), (55, true, 22), (56, true, 4), (57, true, 18), (58, true, 22), (60, true, 22), (62, true, 4), (63, true, 18), (65, true, 22), (66, true, 56), (67, true, 6), (68, true, 34), (69, true, 62), (70, true, 40), (71, true, 22), (73, true, 34), (76, true, 28), (77, true, 22), (78, true, 9), (80, true, 62), (81, true, 62), (83, true, 62), (84, true, 62), (85, false, 34), (87, true, 260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 ++ [⟨[(1004, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t2_sparse6)
    (cert := [(0, true, 44), (3, true, 44), (5, true, 44), (7, true, 44), (8, true, 44), (9, true, 44), (10, true, 44), (11, true, 44), (12, true, 44), (14, true, 44), (15, true, 33), (17, true, 44), (18, true, 19), (20, true, 19), (21, true, 33), (22, true, 11), (23, true, 77), (24, true, 77), (25, true, 33), (26, true, 77), (27, true, 77), (28, true, 77), (29, true, 77), (30, true, 77), (31, true, 110), (38, true, 44), (39, true, 18), (40, true, 1), (41, true, 19), (42, true, 44), (44, true, 44), (45, true, 44), (47, true, 33), (49, true, 22), (50, true, 33), (52, true, 19), (54, true, 19), (56, true, 19), (58, true, 19), (59, true, 6), (60, true, 7), (61, true, 6), (62, true, 19), (64, true, 6), (65, true, 13), (67, true, 44), (68, true, 44), (72, true, 88), (74, true, 11), (75, true, 33), (77, true, 19), (78, true, 3), (79, true, 44), (80, true, 44), (81, true, 44), (82, true, 44), (83, true, 44), (84, true, 44), (85, false, 44), (86, true, 682)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse6_subset r hr


end ProofLab.Erdos1011N41
