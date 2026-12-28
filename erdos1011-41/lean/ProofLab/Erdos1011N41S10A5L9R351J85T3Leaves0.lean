import ProofLab.Erdos1011N41S10A5L9R351J85T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R351J85t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 3 ++ [⟨[(392, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 3 ++ [⟨[(392, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R351J85t3_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 8), (5, true, 5), (7, true, 5), (8, true, 5), (10, true, 5), (11, true, 11), (12, true, 5), (13, true, 5), (14, true, 3), (16, true, 3), (17, true, 8), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 1), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (30, true, 2), (31, true, 4), (32, true, 5), (33, true, 5), (34, true, 8), (35, true, 3), (36, true, 5), (38, true, 11), (40, true, 5), (41, true, 8), (42, true, 5), (43, false, 3), (44, false, 3)])
    (bcert := [(262, false, 16), (268, false, 6), (646, false, 8), (652, false, 1), (742, false, 1), (748, false, 16), (774, false, 32), (780, false, 32), (782, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R351J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R351J85t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 3 ++ [⟨[(392, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 3 ++ [⟨[(392, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R351J85t3_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 5), (12, true, 3), (13, true, 3), (15, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 1), (21, true, 2), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 2), (28, true, 3), (29, true, 1), (30, true, 1), (31, true, 3), (33, true, 3), (34, true, 3), (35, true, 2), (36, true, 3), (37, true, 1), (38, true, 3), (39, true, 2), (40, true, 3), (41, true, 4), (42, true, 3), (44, true, 3)])
    (bcert := [(262, false, 8), (268, false, 2), (646, false, 5), (652, false, 1), (748, false, 8), (774, false, 16), (780, false, 16), (782, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R351J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
