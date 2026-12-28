import ProofLab.Erdos1011N41S8L5R111J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse1)
    (cert := [(0, true, 8), (2, true, 11), (3, true, 11), (4, true, 5), (5, true, 12), (6, true, 1), (10, true, 1), (11, true, 91), (13, true, 4), (14, true, 12), (18, true, 1), (19, true, 80), (22, true, 16), (23, true, 69), (25, true, 12), (26, true, 11), (27, true, 1), (28, true, 11), (33, true, 12), (34, true, 16), (36, true, 1), (37, true, 1), (38, true, 1), (41, true, 16), (42, true, 16), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 5), (48, true, 11), (49, true, 16), (51, true, 6), (52, true, 10), (53, true, 32), (57, true, 1), (58, true, 9), (59, true, 8), (60, true, 1), (61, true, 16), (62, true, 8), (63, true, 8), (65, true, 32), (66, true, 8), (69, true, 12), (70, true, 12), (72, true, 12), (73, true, 92), (74, true, 11), (75, true, 1), (92, true, 91), (93, false, 80), (94, false, 69)])
    (bcert := [(118, false, 4), (230, false, 4), (236, false, 5), (238, false, 5), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse1)
    (cert := [(0, true, 23), (1, true, 12), (2, true, 23), (3, true, 18), (5, true, 18), (6, true, 5), (7, true, 1), (8, true, 4), (9, true, 5), (10, true, 5), (11, true, 105), (12, true, 5), (14, true, 6), (15, true, 5), (16, true, 2), (17, true, 3), (18, true, 10), (19, true, 82), (20, true, 2), (21, true, 3), (22, true, 6), (24, true, 18), (25, true, 18), (26, true, 18), (28, true, 11), (29, true, 2), (30, true, 5), (31, true, 5), (32, true, 8), (33, true, 23), (35, true, 6), (39, true, 5), (40, true, 5), (41, true, 11), (43, true, 6), (45, true, 5), (48, true, 6), (50, true, 6), (51, true, 6), (54, true, 12), (55, true, 6), (56, true, 6), (57, true, 5), (58, true, 11), (60, true, 5), (61, true, 11), (64, true, 11), (65, true, 29), (67, true, 6), (68, true, 3), (69, true, 28), (70, true, 23), (71, true, 17), (72, true, 28), (73, true, 105), (74, true, 18), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 105), (93, false, 82), (94, true, 18)])
    (bcert := [(1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 5), (1285, false, 5), (1286, false, 5), (1316, false, 5), (1318, false, 5), (1320, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
