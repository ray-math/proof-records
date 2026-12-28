import ProofLab.Erdos1011N41S8L7R215J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R215J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R215J21t2_sparse0)
    (cert := [(0, true, 11), (1, true, 7), (2, true, 11), (4, true, 7), (6, true, 11), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 2), (14, true, 1), (15, true, 3), (16, true, 11), (18, true, 53), (20, true, 11), (21, true, 2), (22, true, 11), (24, true, 13), (25, true, 2), (26, true, 5), (27, true, 6), (28, true, 2), (29, true, 3), (30, true, 1), (33, true, 2), (35, true, 8), (36, true, 3), (37, true, 8), (40, true, 8), (42, true, 3), (43, false, 11), (44, false, 53)])
    (bcert := [(172, false, 2), (1156, false, 8), (1157, false, 8), (1158, false, 8), (1160, false, 8), (1161, false, 5), (1284, false, 8), (1285, false, 8), (1286, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R215J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R215J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R215J21t2_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 1), (16, true, 9), (17, true, 1), (19, true, 2), (23, true, 1), (31, true, 2), (32, true, 2), (34, true, 1), (35, true, 4), (37, true, 2), (38, true, 2), (39, true, 1), (41, true, 1), (43, false, 9), (44, true, 2)])
    (bcert := [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1156, false, 2), (1157, false, 2), (1158, false, 2), (1160, false, 2), (1196, false, 2), (1198, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R215J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
