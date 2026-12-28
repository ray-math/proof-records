import ProofLab.Erdos1011N41S8L5R255J225T1Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R255J225t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 225 1 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 225 1 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R255J225t1_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 4), (4, true, 14), (5, true, 10), (7, true, 10), (8, true, 4), (9, true, 16), (10, true, 14), (11, true, 16), (12, true, 42), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (26, true, 14), (28, true, 14), (30, true, 10), (32, true, 4), (35, true, 8), (36, true, 8), (37, true, 14), (40, true, 7), (41, true, 16), (42, true, 16), (43, true, 16), (44, true, 16), (45, true, 16), (46, true, 16), (47, true, 14), (48, true, 2), (49, false, 42)])
    (bcert := [(102, false, 14), (104, false, 14), (108, false, 14), (110, false, 12), (116, false, 14), (118, false, 14), (120, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R255J225t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R255J225t1_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 225 1 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 225 1 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R255J225t1_sparse0)
    (cert := [(0, true, 14), (2, true, 10), (6, true, 4), (7, true, 14), (8, true, 14), (9, true, 16), (10, true, 14), (11, true, 16), (13, true, 14), (14, true, 2), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (27, true, 14), (28, true, 14), (29, true, 4), (31, true, 10), (33, true, 4), (34, true, 12), (38, true, 4), (39, true, 10), (40, true, 7), (41, true, 16), (42, true, 16), (43, true, 16), (44, true, 16), (45, true, 16), (46, true, 16), (47, true, 14), (48, true, 2), (49, true, 14)])
    (bcert := [(102, false, 14), (104, false, 14), (108, false, 14), (110, false, 12), (116, false, 14), (118, false, 14), (120, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R255J225t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
