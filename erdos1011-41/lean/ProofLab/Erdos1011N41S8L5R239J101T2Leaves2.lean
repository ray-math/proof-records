import ProofLab.Erdos1011N41S8L5R239J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse2)
    (cert := [(0, true, 10), (1, true, 12), (2, true, 11), (3, true, 18), (4, true, 6), (5, true, 5), (7, true, 3), (9, true, 40), (10, true, 5), (11, true, 2), (12, true, 1), (14, true, 6), (15, true, 5), (16, true, 3), (17, true, 11), (18, true, 5), (20, true, 6), (21, true, 14), (22, true, 14), (23, true, 40), (24, true, 4), (25, true, 7), (29, true, 6), (30, true, 3), (32, true, 3), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 8), (39, true, 2), (40, true, 2), (42, true, 1), (44, true, 4), (45, true, 1), (46, true, 4), (47, true, 4), (48, true, 8), (49, true, 4), (51, true, 1), (53, true, 2), (54, true, 2), (55, true, 1), (56, true, 10), (57, true, 4), (59, true, 8), (60, true, 4), (63, true, 1), (64, true, 6), (65, true, 3), (66, true, 10), (67, true, 4), (68, true, 15), (69, true, 15), (70, true, 15), (71, true, 6), (73, true, 3), (74, true, 4), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, false, 40), (82, true, 14), (83, true, 14), (84, true, 16), (85, false, 40), (86, false, 1), (87, false, 10)])
    (bcert := [(1140, false, 1), (1142, false, 1), (1144, false, 1), (1172, false, 1), (1176, false, 1), (1204, false, 1), (1208, false, 1), (1236, false, 1), (1240, false, 1), (1268, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse2)
    (cert := [(0, true, 8), (1, true, 10), (2, true, 8), (4, true, 6), (6, true, 2), (8, true, 2), (10, true, 2), (13, true, 2), (14, true, 6), (15, true, 2), (17, true, 8), (18, true, 2), (19, true, 2), (20, true, 6), (22, true, 4), (23, true, 22), (24, true, 2), (26, true, 6), (27, true, 6), (28, true, 10), (29, true, 6), (31, true, 6), (33, true, 2), (34, true, 2), (35, true, 2), (38, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (56, true, 8), (58, true, 2), (61, true, 2), (62, true, 2), (64, true, 8), (65, true, 3), (66, true, 8), (67, true, 2), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 6), (72, true, 2), (74, true, 2), (82, true, 4), (84, true, 10), (85, false, 22), (87, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
