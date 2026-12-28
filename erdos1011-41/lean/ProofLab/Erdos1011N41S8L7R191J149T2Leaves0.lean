import ProofLab.Erdos1011N41S8L7R191J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t2_sparse0)
    (cert := [(0, true, 109), (1, true, 80), (3, true, 100), (4, true, 44), (5, true, 3), (6, true, 92), (7, true, 71), (9, true, 264), (12, true, 3), (13, true, 15), (14, true, 2), (15, true, 12), (16, true, 12), (17, true, 12), (19, true, 17), (20, true, 174), (24, true, 17), (25, true, 71), (27, true, 12), (29, true, 3), (30, true, 3), (31, true, 17), (32, true, 10), (33, true, 7), (34, true, 17), (35, true, 76), (36, true, 17), (37, true, 27), (38, true, 12), (39, true, 76), (40, true, 88), (41, true, 12), (43, true, 6), (44, true, 53), (45, true, 100), (46, true, 97), (47, true, 41), (48, true, 12), (49, true, 56), (51, true, 17), (52, true, 12), (53, true, 3), (54, true, 3), (55, true, 15), (56, true, 12), (58, true, 12), (59, true, 3), (60, false, 264), (61, false, 174)])
    (bcert := [(1188, false, 12), (1190, false, 12), (1192, false, 12), (1196, false, 12), (1198, false, 9), (1204, false, 12), (1208, false, 12), (1316, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t2_sparse0)
    (cert := [(0, true, 5), (1, true, 7), (2, true, 6), (4, true, 4), (5, true, 2), (6, true, 6), (7, true, 5), (8, true, 3), (10, true, 6), (11, true, 12), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 1), (18, true, 1), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 1), (26, true, 2), (28, true, 3), (29, true, 3), (30, true, 3), (32, true, 4), (40, true, 1), (42, true, 2), (43, true, 1), (44, true, 4), (45, true, 3), (46, true, 3), (47, true, 6), (48, true, 2), (50, true, 3), (52, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (61, true, 2), (62, false, 6), (63, false, 12)])
    (bcert := [(1188, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1208, false, 1), (1316, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
