import ProofLab.Erdos1011N41S8L5R111J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse4)
    (cert := [(1, true, 7), (2, true, 7), (4, true, 7), (6, true, 13), (7, true, 7), (8, true, 3), (9, true, 7), (11, true, 1), (12, true, 4), (16, true, 4), (17, true, 6), (18, true, 7), (19, true, 7), (25, true, 4), (26, true, 4), (28, true, 3), (29, true, 2), (30, true, 7), (32, true, 7), (33, true, 1), (38, true, 4), (40, true, 4), (41, true, 4), (46, true, 9), (48, true, 3), (49, true, 7), (50, true, 1), (52, true, 2), (54, true, 2), (59, true, 4), (61, true, 4), (63, true, 7), (64, true, 7), (67, false, 6), (69, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse4)
    (cert := [(0, true, 69), (3, true, 6), (4, true, 64), (5, true, 5), (6, true, 65), (7, true, 60), (8, true, 27), (9, true, 33), (10, true, 3), (12, true, 30), (13, true, 5), (14, true, 4), (15, true, 9), (16, true, 30), (17, true, 5), (20, true, 4), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 4), (25, true, 30), (26, true, 30), (27, true, 9), (28, true, 35), (29, true, 35), (30, true, 20), (31, true, 4), (33, true, 60), (34, true, 9), (35, true, 9), (36, true, 9), (37, true, 4), (38, true, 33), (39, true, 27), (41, true, 30), (42, true, 60), (43, true, 60), (44, true, 39), (45, true, 9), (46, true, 44), (47, true, 46), (49, true, 60), (51, true, 4), (53, true, 30), (55, true, 9), (56, true, 9), (57, true, 9), (58, true, 4), (60, true, 30), (61, true, 30), (62, true, 69), (63, true, 69), (64, true, 54), (65, true, 4), (66, true, 5), (67, false, 5), (68, true, 159)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
