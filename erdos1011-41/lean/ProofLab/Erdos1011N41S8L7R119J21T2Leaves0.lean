import ProofLab.Erdos1011N41S8L7R119J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t2_sparse0)
    (cert := [(1, true, 1), (5, true, 2), (6, true, 2), (10, true, 3), (11, true, 12), (12, true, 3), (13, true, 3), (15, true, 2), (18, true, 2), (19, true, 89), (21, true, 1), (22, true, 21), (23, true, 3), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 3), (29, true, 2), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 21), (34, true, 1), (35, true, 14), (36, true, 3), (37, true, 21), (38, true, 14), (39, true, 7), (41, true, 2), (42, true, 1), (47, false, 89)])
    (bcert := [(110, false, 4), (140, false, 4), (172, false, 5), (230, false, 5), (260, false, 5), (292, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t2_sparse0)
    (cert := [(0, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 1), (14, true, 3), (16, true, 1), (17, true, 3), (20, true, 2), (40, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (48, false, 3), (50, false, 3)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1318, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
