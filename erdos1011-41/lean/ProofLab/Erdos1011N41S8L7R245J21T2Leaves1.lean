import ProofLab.Erdos1011N41S8L7R245J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J21t2_sparse1)
    (cert := [(1, true, 26), (2, true, 25), (4, true, 7), (5, true, 71), (6, true, 16), (8, true, 71), (9, true, 41), (10, true, 93), (11, true, 32), (12, true, 31), (13, true, 79), (14, true, 71), (15, true, 82), (17, true, 8), (18, true, 51), (19, true, 42), (20, true, 49), (21, true, 28), (22, true, 57), (23, true, 57), (25, true, 22), (26, true, 8), (27, true, 71), (28, true, 71), (29, true, 49), (30, true, 22), (31, true, 8), (33, true, 5), (34, true, 17), (37, true, 22), (39, true, 22), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 71), (47, true, 49), (48, true, 8), (51, true, 22), (57, true, 49), (58, false, 82), (59, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J21t2_sparse1)
    (cert := [(0, true, 12), (3, true, 8), (4, true, 6), (7, true, 6), (8, true, 14), (9, true, 9), (10, true, 20), (11, true, 6), (12, true, 10), (13, true, 10), (16, true, 6), (18, true, 4), (19, true, 8), (20, true, 14), (21, true, 6), (22, true, 10), (23, true, 10), (24, true, 30), (26, true, 1), (27, true, 13), (28, true, 13), (29, true, 11), (30, true, 3), (32, true, 3), (34, true, 3), (35, true, 6), (36, true, 3), (38, true, 9), (40, true, 9), (41, true, 5), (42, true, 3), (45, true, 3), (46, true, 13), (47, true, 6), (49, true, 3), (50, true, 1), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 11), (58, true, 6), (59, false, 30)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1164, false, 4), (1196, false, 4), (1260, false, 4), (1292, false, 4), (1324, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
