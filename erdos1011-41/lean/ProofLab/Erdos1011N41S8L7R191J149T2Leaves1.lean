import ProofLab.Erdos1011N41S8L7R191J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t2_sparse1)
    (cert := [(0, true, 8), (1, true, 11), (2, true, 14), (3, true, 2), (4, true, 13), (6, true, 11), (7, true, 11), (8, true, 7), (10, true, 7), (12, true, 8), (13, true, 5), (14, true, 8), (15, true, 8), (16, true, 3), (17, true, 5), (18, true, 10), (19, true, 2), (21, true, 3), (22, true, 8), (24, true, 3), (27, true, 3), (28, true, 1), (29, true, 4), (30, true, 3), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 3), (36, true, 8), (38, true, 4), (39, true, 13), (40, true, 14), (41, true, 14), (42, true, 11), (43, true, 8), (44, true, 3), (45, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 10), (55, false, 7), (56, true, 8)])
    (bcert := [(1188, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1198, false, 2), (1204, false, 2), (1208, false, 2), (1316, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t2_sparse1)
    (cert := [(0, true, 3), (2, true, 33), (3, true, 23), (4, true, 34), (5, true, 20), (6, true, 25), (7, true, 23), (8, true, 3), (9, true, 1), (11, true, 32), (14, true, 22), (15, true, 22), (16, true, 12), (17, true, 10), (18, true, 22), (19, true, 11), (20, true, 2), (22, true, 22), (23, true, 1), (24, true, 12), (25, true, 1), (26, true, 1), (27, true, 10), (28, true, 11), (30, true, 6), (31, true, 6), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 20), (38, true, 11), (39, true, 24), (40, true, 24), (41, true, 34), (42, true, 35), (43, true, 22), (46, true, 1), (47, true, 2), (48, true, 10), (53, false, 1), (54, true, 22), (55, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
