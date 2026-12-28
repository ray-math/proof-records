import ProofLab.Erdos1011N41S10A5L5R125J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 3 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 3 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t3_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 18), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 2), (22, true, 92), (26, true, 20), (28, true, 20), (30, true, 20), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 2), (42, true, 6), (43, true, 6), (44, true, 4), (45, true, 4), (46, true, 6), (48, true, 20), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 10), (56, true, 2), (57, true, 6), (58, true, 6), (59, true, 6), (61, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 3 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 3 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t3_sparse0)
    (cert := [(0, true, 30), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 6), (17, true, 2), (18, true, 2), (19, true, 2), (23, true, 30), (24, true, 28), (25, true, 6), (27, true, 6), (29, true, 6), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 6), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 3), (56, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, false, 28), (61, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
