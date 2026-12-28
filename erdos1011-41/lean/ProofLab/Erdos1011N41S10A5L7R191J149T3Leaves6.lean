import ProofLab.Erdos1011N41S10A5L7R191J149T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse6)
    (cert := [(0, true, 23), (1, true, 5), (2, true, 10), (3, true, 20), (4, true, 23), (5, true, 20), (6, true, 1), (7, true, 20), (8, true, 20), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 2), (14, true, 1), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 11), (20, true, 9), (21, true, 3), (22, true, 3), (23, true, 14), (24, true, 8), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 20), (34, true, 20), (35, true, 12), (36, true, 20), (37, true, 20), (38, true, 8), (39, true, 3), (40, true, 3), (41, true, 1), (42, true, 2), (43, true, 3), (44, true, 20), (45, true, 20), (46, true, 8), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 8), (56, true, 20), (57, true, 20), (58, true, 4), (59, true, 4), (60, true, 20), (61, true, 3), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 23), (66, true, 12), (67, true, 2), (68, true, 3), (69, true, 17), (70, true, 23), (71, true, 13), (72, true, 1), (73, true, 6), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 4), (78, true, 4), (79, true, 3), (80, true, 1), (81, true, 2), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 8), (86, true, 8), (87, true, 4), (88, true, 6), (89, true, 18), (90, true, 23), (91, true, 23), (92, true, 22), (93, true, 20), (94, true, 3), (95, true, 40), (96, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
