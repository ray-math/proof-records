import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse4)
    (cert := [(0, true, 2), (2, true, 25), (3, true, 2), (4, true, 25), (6, true, 13), (7, true, 29), (8, true, 27), (9, true, 27), (10, true, 11), (12, true, 11), (13, true, 9), (14, true, 27), (17, true, 1), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 16), (22, true, 27), (23, true, 27), (24, true, 2), (25, true, 14), (26, true, 42), (27, true, 16), (29, true, 14), (30, true, 2), (31, true, 27), (32, true, 13), (33, true, 28), (35, true, 55), (36, true, 57), (37, true, 13), (38, true, 29), (39, true, 28), (41, true, 5), (42, true, 11), (43, true, 16), (44, true, 16), (45, true, 16), (46, true, 11), (47, true, 22), (48, true, 11), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 12), (56, true, 27), (57, true, 29), (58, true, 18), (59, true, 27), (60, true, 41), (61, false, 2), (62, true, 54), (63, false, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse4)
    (cert := [(0, true, 1), (1, true, 1), (3, true, 1), (5, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (25, true, 1), (28, true, 6), (32, true, 3), (34, true, 2), (35, true, 1), (39, true, 1), (40, true, 1), (47, true, 1), (49, true, 1), (55, true, 1), (57, true, 1), (59, true, 1), (64, false, 7)])
    (bcert := [(366, false, 3), (428, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
