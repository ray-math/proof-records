import ProofLab.Erdos1011N41S8L7R245J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J21t2_sparse0)
    (cert := [(0, true, 18), (2, true, 2), (3, true, 3), (4, true, 15), (6, true, 19), (7, true, 4), (8, true, 18), (11, true, 4), (12, true, 3), (13, true, 15), (14, true, 18), (15, true, 4), (16, true, 1), (17, true, 6), (18, true, 16), (19, true, 57), (21, true, 3), (22, true, 9), (23, true, 3), (24, true, 3), (25, true, 3), (27, true, 2), (29, true, 3), (30, true, 3), (31, true, 6), (32, true, 12), (34, true, 12), (35, true, 12), (37, true, 11), (38, true, 14), (39, true, 3), (40, true, 1), (41, true, 12), (42, true, 1), (43, true, 1), (44, true, 1), (46, true, 1), (48, true, 1), (50, false, 57)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1164, false, 1), (1196, false, 1), (1260, false, 1), (1292, false, 1), (1324, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J21t2_sparse0)
    (cert := [(0, true, 10), (1, true, 8), (3, true, 4), (5, true, 2), (6, true, 10), (7, true, 4), (8, true, 6), (9, true, 12), (10, true, 16), (12, true, 4), (13, true, 6), (14, true, 6), (15, true, 4), (17, true, 4), (18, true, 6), (20, true, 4), (23, true, 8), (24, true, 8), (26, true, 8), (28, true, 4), (31, true, 2), (33, true, 2), (36, true, 2), (37, true, 5), (38, true, 2), (42, true, 6), (43, true, 4), (44, true, 4), (45, true, 2), (46, true, 4), (47, true, 4), (49, true, 2), (50, true, 4), (51, false, 16), (52, false, 12)])
    (bcert := [(1126, false, 2), (1132, false, 4), (1133, false, 4), (1142, false, 2), (1158, false, 2), (1164, false, 4), (1190, false, 2), (1196, false, 4), (1206, false, 2), (1254, false, 2), (1260, false, 4), (1286, false, 2), (1292, false, 4), (1318, false, 2), (1324, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
