import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse5)
    (cert := [(0, true, 20), (1, true, 4), (2, true, 2), (3, true, 10), (4, true, 18), (5, true, 20), (6, true, 2), (7, true, 18), (8, true, 18), (9, true, 10), (10, true, 18), (11, true, 18), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 18), (22, true, 18), (23, true, 3), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 16), (33, true, 18), (34, true, 18), (35, true, 8), (36, true, 2), (37, true, 18), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 18), (42, true, 18), (43, true, 3), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 3), (53, true, 18), (54, true, 18), (55, true, 3), (56, true, 18), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 20), (64, true, 12), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 20), (69, true, 8), (70, true, 2), (71, true, 18), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 12), (77, true, 9), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 3), (87, true, 3), (88, true, 12), (89, true, 9), (90, true, 3), (91, true, 6), (92, true, 16), (93, true, 20), (94, true, 10), (95, true, 20), (96, true, 18), (97, true, 2), (98, true, 18), (99, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
