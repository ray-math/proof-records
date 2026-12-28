import ProofLab.Erdos1011N41S10A5L7R127J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t3_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (5, true, 12), (6, true, 10), (7, true, 1), (8, true, 1), (9, true, 12), (10, true, 2), (11, true, 12), (12, true, 12), (14, true, 1), (15, true, 12), (16, true, 1), (17, true, 36), (18, true, 12), (19, true, 12), (21, true, 12), (22, true, 12), (24, true, 180), (27, true, 48), (29, true, 48), (31, true, 13), (32, true, 13), (33, true, 13), (34, true, 5), (35, true, 4), (37, true, 48), (39, true, 13), (40, true, 13), (41, true, 13), (43, true, 9), (46, true, 48), (49, true, 12), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 13), (54, true, 13), (55, true, 13), (56, true, 8), (57, true, 1), (58, true, 12), (59, true, 12), (60, true, 12), (62, true, 12), (63, true, 24), (65, true, 12), (67, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t3_sparse0)
    (cert := [(2, true, 4), (3, true, 4), (4, true, 4), (7, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (15, true, 4), (17, true, 10), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 2), (25, true, 4), (26, true, 56), (28, true, 14), (30, true, 14), (31, true, 4), (32, true, 4), (33, true, 4), (36, true, 2), (38, true, 14), (39, true, 4), (40, true, 4), (42, true, 2), (43, true, 4), (44, true, 4), (45, true, 4), (47, true, 2), (48, true, 4), (50, true, 14), (53, true, 4), (54, true, 4), (55, true, 4), (57, true, 2), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 2), (63, true, 7), (64, true, 4), (67, true, 4), (68, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
