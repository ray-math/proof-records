import ProofLab.Erdos1011N41S8L7R245J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J149t3_sparse1)
    (cert := [(0, true, 8), (3, true, 8), (5, true, 4), (7, true, 4), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 24), (23, true, 4), (24, true, 2), (25, true, 4), (29, true, 4), (31, true, 4), (34, true, 4), (37, true, 4), (38, true, 1), (39, true, 4), (40, true, 8), (41, true, 8), (42, true, 2), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (56, false, 24)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1164, false, 4), (1196, false, 4), (1260, false, 4), (1261, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J149t3_sparse1)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (4, true, 2), (5, true, 3), (6, true, 4), (7, true, 5), (8, true, 3), (11, true, 2), (12, true, 1), (13, true, 5), (14, true, 3), (15, true, 4), (16, true, 4), (17, true, 6), (18, true, 1), (19, true, 1), (21, true, 4), (22, true, 1), (24, true, 4), (26, true, 1), (27, true, 1), (28, true, 1), (30, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (38, true, 2), (39, true, 5), (40, true, 6), (41, true, 6), (42, true, 1), (43, true, 1), (44, true, 1), (56, true, 4)])
    (bcert := [(134, false, 4), (140, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
