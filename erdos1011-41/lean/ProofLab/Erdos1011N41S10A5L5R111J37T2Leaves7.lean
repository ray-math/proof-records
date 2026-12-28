import ProofLab.Erdos1011N41S10A5L5R111J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J37t2_sparse7)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (10, true, 6), (12, true, 8), (13, true, 2), (14, true, 2), (15, true, 8), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 6), (21, true, 6), (22, true, 4), (24, true, 16), (27, true, 8), (28, true, 8), (29, true, 24), (30, true, 8), (31, true, 2), (32, true, 6), (34, true, 6), (36, true, 4), (37, true, 6), (39, true, 6), (40, true, 4), (41, true, 6), (43, true, 2), (45, true, 4), (46, true, 8), (47, true, 2), (48, true, 8), (49, true, 2), (50, true, 2), (51, true, 4), (52, true, 8), (53, true, 2), (56, true, 20), (59, true, 2), (60, true, 4), (61, true, 4), (62, true, 2), (64, true, 6), (66, true, 2), (67, true, 4), (68, true, 8), (69, true, 2), (70, true, 8), (73, true, 8), (75, true, 4), (76, true, 3), (77, true, 2), (79, true, 8), (80, true, 8), (81, true, 8), (82, false, 16), (83, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J37t2_sparse7)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 7), (3, true, 7), (4, true, 7), (6, true, 7), (7, true, 14), (8, true, 14), (9, true, 2), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 10), (15, true, 12), (16, true, 4), (17, true, 14), (18, true, 6), (19, true, 12), (20, true, 12), (21, true, 8), (22, true, 4), (23, true, 168), (25, true, 14), (26, true, 14), (30, true, 12), (33, true, 24), (35, true, 24), (36, true, 10), (37, true, 2), (38, true, 2), (39, true, 10), (42, true, 24), (44, true, 24), (46, true, 12), (49, true, 12), (51, true, 24), (52, true, 12), (54, true, 14), (55, true, 4), (57, true, 4), (58, true, 14), (60, true, 24), (61, true, 10), (62, true, 14), (63, true, 24), (65, true, 8), (66, true, 2), (67, true, 14), (69, true, 12), (70, true, 14), (71, true, 2), (72, true, 2), (73, true, 14), (74, true, 2), (75, true, 2), (76, true, 6), (78, true, 6), (80, true, 14), (81, true, 14), (82, true, 28), (83, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
