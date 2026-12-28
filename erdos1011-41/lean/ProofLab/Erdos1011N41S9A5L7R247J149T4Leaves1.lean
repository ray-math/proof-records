import ProofLab.Erdos1011N41S9A5L7R247J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t4_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (3, true, 10), (4, true, 4), (5, true, 10), (9, true, 6), (10, true, 6), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (19, true, 4), (23, true, 10), (26, true, 10), (28, true, 4), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (37, true, 4), (40, true, 4), (42, true, 4), (44, true, 2), (47, true, 2), (49, true, 8), (50, true, 6), (51, true, 2), (52, true, 3), (53, true, 10), (54, true, 4), (55, true, 10), (57, true, 30), (58, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t4_sparse1)
    (cert := [(3, true, 4), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 4), (13, true, 2), (14, true, 2), (15, true, 14), (16, true, 4), (17, true, 4), (18, true, 4), (20, true, 4), (21, true, 2), (22, true, 96), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 18), (29, true, 4), (30, true, 4), (34, true, 4), (35, true, 4), (36, true, 18), (38, true, 4), (39, true, 10), (40, true, 4), (41, true, 18), (43, true, 4), (44, true, 4), (45, true, 2), (46, true, 4), (47, true, 4), (48, true, 36), (51, true, 9), (57, false, 96)])
    (bcert := [(366, false, 6), (396, false, 10), (428, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
