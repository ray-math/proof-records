import ProofLab.Erdos1011N41S10A5L7R127J21T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t4_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 10), (4, true, 1), (5, true, 1), (6, true, 12), (7, true, 2), (8, true, 12), (9, true, 12), (10, true, 1), (11, true, 12), (12, true, 1), (13, true, 36), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 12), (22, true, 180), (27, true, 48), (36, true, 48), (40, true, 13), (41, true, 13), (42, true, 13), (43, true, 5), (44, true, 4), (45, true, 48), (48, true, 13), (49, true, 13), (50, true, 13), (51, true, 9), (53, true, 48), (55, true, 12), (56, true, 12), (57, true, 12), (58, true, 12), (59, true, 13), (60, true, 13), (61, true, 13), (62, true, 8), (64, true, 1), (65, true, 12), (66, true, 12), (67, true, 12), (69, true, 12), (71, true, 24), (72, true, 12), (74, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t4_sparse0)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (3, true, 48), (6, true, 48), (8, true, 48), (9, true, 48), (11, true, 48), (13, true, 16), (14, true, 29), (15, true, 29), (17, true, 32), (19, true, 32), (20, true, 29), (21, true, 29), (23, true, 48), (24, true, 29), (25, true, 29), (26, true, 32), (28, true, 16), (29, true, 16), (30, true, 29), (31, true, 29), (32, true, 29), (33, true, 19), (34, true, 10), (35, true, 16), (37, true, 48), (38, true, 29), (39, true, 29), (40, true, 19), (41, true, 48), (42, true, 19), (44, true, 7), (46, true, 16), (47, true, 48), (48, true, 19), (50, true, 38), (51, true, 36), (52, true, 16), (54, true, 48), (55, true, 16), (56, true, 48), (59, true, 19), (60, true, 19), (61, true, 19), (62, true, 31), (63, true, 5), (65, true, 19), (66, true, 19), (67, true, 19), (68, true, 17), (69, true, 19), (70, true, 29), (71, true, 3), (72, true, 48), (74, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
