import ProofLab.Erdos1011N41S10A5L9R981J85T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse4)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 4), (4, true, 4), (6, true, 8), (7, true, 1), (8, true, 4), (10, true, 2), (11, true, 2), (15, true, 8), (16, true, 10), (17, true, 8), (18, true, 3), (19, true, 8), (21, true, 2), (22, true, 2), (24, true, 10), (27, true, 5), (29, true, 5), (30, true, 5), (31, true, 8), (32, true, 5), (34, true, 2), (35, true, 1), (36, true, 4), (38, true, 2), (40, true, 5), (41, true, 2), (42, true, 5), (43, true, 4), (45, true, 8), (46, true, 3), (47, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (53, true, 8), (55, true, 5), (58, true, 5), (59, true, 5), (60, true, 10), (61, true, 5), (63, true, 8), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 2), (70, true, 2), (72, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (80, true, 2), (81, true, 2), (83, true, 5), (84, true, 6), (85, true, 10), (86, true, 10), (87, true, 8), (88, true, 2), (89, true, 8), (91, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse4)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 5), (3, true, 3), (5, true, 3), (6, true, 8), (9, true, 2), (12, true, 10), (13, true, 4), (14, true, 2), (15, true, 8), (16, true, 10), (17, true, 8), (18, true, 10), (19, true, 8), (20, true, 2), (22, true, 2), (23, true, 7), (25, true, 3), (26, true, 5), (28, true, 5), (30, true, 5), (31, true, 10), (33, true, 5), (37, true, 5), (38, true, 2), (39, true, 5), (41, true, 2), (42, true, 5), (43, true, 3), (44, true, 1), (45, true, 3), (46, true, 8), (47, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 8), (54, true, 5), (56, true, 8), (57, true, 5), (59, true, 5), (61, true, 10), (62, true, 5), (64, true, 2), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (77, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 5), (84, true, 7), (86, true, 3), (87, true, 8), (88, true, 2), (89, true, 8), (90, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
