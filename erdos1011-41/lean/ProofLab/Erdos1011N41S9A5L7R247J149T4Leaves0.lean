import ProofLab.Erdos1011N41S9A5L7R247J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 2), (1, true, 3), (2, true, 5), (3, true, 5), (4, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (17, true, 2), (19, true, 5), (21, true, 5), (23, true, 10), (24, true, 5), (26, true, 2), (27, true, 5), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 15), (37, true, 15), (38, true, 10), (40, true, 2), (41, true, 2), (45, true, 2), (47, true, 2), (49, true, 5), (50, true, 5), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 3), (56, true, 5), (57, true, 3), (58, true, 10), (60, false, 5), (61, false, 15)])
    (bcert := [(396, false, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 30), (22, true, 2), (23, true, 2), (25, true, 6), (28, true, 2), (29, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 6), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 6), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 12), (55, true, 3), (59, true, 2), (61, true, 2), (62, false, 30)])
    (bcert := [(366, false, 2), (396, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
