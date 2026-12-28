import ProofLab.Erdos1011N41S8L7R245J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J149t3_sparse0)
    (cert := [(0, true, 26), (2, true, 18), (3, true, 10), (5, true, 12), (6, true, 16), (8, true, 6), (9, true, 24), (11, true, 6), (12, true, 8), (13, true, 6), (14, true, 12), (16, true, 6), (17, true, 6), (18, true, 8), (19, true, 2), (20, true, 2), (23, true, 6), (24, true, 8), (26, true, 8), (27, true, 8), (30, true, 8), (33, true, 2), (35, true, 2), (38, true, 2), (40, true, 2), (41, true, 3), (42, true, 10), (43, true, 18), (44, true, 18), (45, true, 12), (49, true, 8), (50, true, 8), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 8), (57, true, 8), (58, true, 8), (59, false, 8), (60, false, 24)])
    (bcert := [(1126, false, 8), (1132, false, 8), (1133, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1164, false, 8), (1166, false, 8), (1190, false, 8), (1196, false, 8), (1198, false, 8), (1206, false, 6), (1254, false, 8), (1260, false, 8), (1262, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J149t3_sparse0)
    (cert := [(0, true, 5), (1, true, 4), (3, true, 7), (4, true, 6), (6, true, 9), (7, true, 6), (10, true, 7), (13, true, 6), (14, true, 9), (15, true, 3), (16, true, 6), (17, true, 6), (18, true, 10), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 3), (23, true, 6), (25, true, 1), (28, true, 1), (29, true, 1), (31, true, 1), (32, true, 3), (34, true, 3), (36, true, 1), (37, true, 2), (39, true, 3), (41, true, 3), (42, true, 6), (43, true, 9), (44, true, 10), (45, true, 1), (46, true, 6), (47, true, 3), (48, true, 1), (60, true, 7)])
    (bcert := [(134, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
