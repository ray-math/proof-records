import ProofLab.Erdos1011N41S10A5L9R471J85T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse5)
    (cert := [(0, true, 25), (1, true, 25), (2, true, 10), (3, true, 20), (4, true, 25), (5, true, 3), (6, true, 6), (7, true, 25), (8, true, 10), (9, true, 25), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 10), (14, true, 7), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 10), (21, true, 5), (22, true, 25), (23, true, 15), (24, true, 10), (25, true, 14), (26, true, 20), (27, true, 10), (28, true, 7), (29, true, 5), (30, true, 5), (31, true, 3), (32, true, 4), (33, true, 7), (34, true, 10), (35, true, 20), (36, true, 7), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 13), (41, true, 1), (42, true, 13), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 10), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 10), (54, true, 5), (55, true, 5), (56, true, 1), (57, true, 4), (58, true, 25), (59, true, 5), (60, true, 5), (61, true, 10), (62, true, 10), (63, true, 25), (64, true, 5), (65, true, 7), (66, true, 3), (67, true, 25), (68, true, 18), (69, true, 22), (70, true, 20), (71, true, 5), (72, true, 40), (73, true, 14), (74, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
