import ProofLab.Erdos1011N41S8L5R239J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse5)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 3), (5, true, 3), (6, true, 2), (7, true, 2), (11, true, 10), (13, true, 2), (14, true, 3), (15, true, 3), (18, true, 2), (19, true, 30), (20, true, 23), (22, true, 3), (23, true, 2), (24, true, 1), (25, true, 1), (26, true, 3), (27, true, 3), (29, true, 3), (31, true, 3), (33, true, 3), (35, true, 3), (36, true, 3), (39, true, 3), (41, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (48, true, 5), (50, true, 3), (52, true, 5), (53, true, 1), (54, true, 3), (55, true, 1), (56, true, 3), (57, true, 3), (58, true, 6), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (69, false, 10), (70, false, 30), (71, true, 6), (72, false, 23)])
    (bcert := [(1140, false, 3), (1142, false, 3), (1144, false, 3), (1172, false, 3), (1204, false, 3), (1236, false, 3), (1268, false, 3), (1270, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse5)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 9), (3, true, 9), (4, true, 9), (6, true, 1), (7, true, 10), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 20), (12, true, 3), (13, true, 10), (14, true, 12), (15, true, 12), (16, true, 3), (17, true, 3), (18, true, 10), (19, true, 67), (21, true, 9), (22, true, 6), (23, true, 10), (24, true, 5), (25, true, 5), (26, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 6), (32, true, 3), (34, true, 3), (35, true, 3), (37, true, 3), (38, true, 3), (40, true, 3), (41, true, 6), (42, true, 3), (43, true, 3), (44, true, 3), (46, true, 3), (47, true, 13), (49, true, 3), (50, true, 6), (51, true, 3), (52, true, 13), (53, true, 5), (54, true, 12), (55, true, 2), (56, true, 12), (57, true, 12), (58, true, 15), (59, true, 9), (60, true, 3), (61, true, 3), (69, false, 20), (70, false, 67), (71, true, 24), (72, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
