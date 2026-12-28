import ProofLab.Erdos1011N41S8L7R63J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R63J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R63J21t3_sparse0)
    (cert := [(0, true, 85), (1, true, 7), (2, true, 76), (3, true, 16), (4, true, 16), (5, true, 37), (6, true, 30), (7, true, 97), (10, true, 97), (11, true, 37), (12, true, 12), (13, true, 5), (15, true, 7), (16, true, 21), (17, true, 21), (18, true, 5), (19, true, 389), (21, true, 21), (23, true, 12), (25, true, 21), (27, true, 60), (28, true, 12), (31, true, 5), (32, true, 54), (34, true, 21), (36, true, 60), (37, true, 30), (38, true, 30), (39, true, 67), (42, true, 14), (44, true, 46), (45, true, 63), (48, true, 5), (50, true, 9), (52, true, 54), (53, true, 6), (55, true, 36), (56, true, 5), (57, true, 27), (59, true, 20), (60, true, 5), (61, true, 16), (62, true, 90), (63, true, 30), (64, true, 60), (65, true, 7), (66, false, 389)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R63J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R63J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R63J21t3_sparse0)
    (cert := [(0, true, 20), (5, true, 12), (6, true, 12), (7, true, 14), (8, true, 6), (9, true, 5), (10, true, 20), (11, true, 12), (12, true, 2), (14, true, 6), (16, true, 7), (17, true, 7), (18, true, 6), (20, true, 12), (21, true, 7), (22, true, 66), (24, true, 6), (25, true, 7), (26, true, 8), (29, true, 6), (30, true, 6), (33, true, 20), (34, true, 7), (35, true, 8), (38, true, 8), (40, true, 1), (41, true, 7), (42, true, 4), (43, true, 4), (46, true, 13), (47, true, 8), (49, true, 6), (50, true, 4), (51, true, 5), (52, true, 12), (53, true, 13), (54, true, 1), (56, true, 6), (58, true, 20), (60, true, 6), (61, true, 1), (62, true, 20), (63, true, 12), (64, true, 8), (66, true, 12), (67, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R63J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
