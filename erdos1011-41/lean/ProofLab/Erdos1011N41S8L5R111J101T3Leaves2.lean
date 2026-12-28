import ProofLab.Erdos1011N41S8L5R111J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse2)
    (cert := [(0, true, 1), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 1), (9, true, 1), (11, true, 2), (12, true, 2), (13, true, 1), (16, true, 2), (17, true, 9), (18, true, 2), (19, true, 21), (22, true, 1), (23, true, 2), (25, true, 2), (30, true, 1), (31, true, 1), (33, true, 3), (35, true, 1), (37, true, 2), (39, true, 1), (41, true, 3), (43, true, 1), (45, true, 2), (47, true, 3), (48, true, 2), (51, true, 5), (53, true, 3), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 4), (63, true, 1), (66, true, 1), (67, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (73, true, 1), (74, true, 2), (76, false, 9), (77, false, 21)])
    (bcert := [(118, false, 1), (246, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse2)
    (cert := [(0, true, 13), (1, true, 3), (2, true, 17), (3, true, 17), (5, true, 10), (6, true, 7), (7, true, 3), (8, true, 3), (9, true, 4), (10, true, 3), (11, true, 17), (12, true, 2), (13, true, 7), (14, true, 3), (15, true, 15), (16, true, 2), (17, true, 95), (18, true, 10), (20, true, 10), (21, true, 7), (23, true, 10), (24, true, 3), (26, true, 3), (27, true, 7), (28, true, 3), (29, true, 4), (30, true, 13), (31, true, 7), (32, true, 9), (34, true, 3), (35, true, 10), (36, true, 3), (38, true, 2), (39, true, 7), (40, true, 9), (42, true, 3), (43, true, 10), (44, true, 3), (46, true, 2), (47, true, 9), (49, true, 2), (50, true, 19), (52, true, 3), (53, true, 12), (54, true, 2), (55, true, 1), (57, true, 2), (58, true, 2), (61, true, 8), (62, true, 4), (64, true, 2), (65, true, 3), (66, true, 13), (67, true, 13), (68, true, 18), (69, true, 20), (70, true, 20), (71, true, 10), (72, true, 3), (73, true, 7), (74, true, 17), (75, true, 15), (76, false, 95), (77, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
