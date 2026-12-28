import ProofLab.Erdos1011N41S10A5L9R471J85T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 6), (21, true, 2), (22, true, 21), (23, true, 5), (26, true, 2), (27, true, 2), (33, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 1), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 1), (57, true, 2), (58, true, 5), (60, true, 13), (62, true, 2), (63, true, 1), (64, true, 3), (69, false, 21)])
    (bcert := [(142, false, 5), (268, false, 3), (622, false, 5), (646, false, 1), (654, false, 11), (748, false, 5), (772, false, 3), (780, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse0)
    (cert := [(1, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (24, true, 38), (25, true, 6), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 4), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 6), (38, true, 4), (39, true, 2), (40, true, 6), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 12), (50, true, 2), (51, true, 2), (53, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (65, true, 3), (66, true, 2), (67, true, 2), (70, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
