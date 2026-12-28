import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (30, true, 2), (33, true, 1), (36, true, 3), (38, true, 1), (39, true, 3), (41, true, 3), (42, true, 1), (44, true, 1), (45, true, 1), (48, true, 2), (49, true, 1), (50, true, 2), (51, true, 1), (52, true, 1), (59, true, 2), (69, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (83, true, 2), (90, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (102, true, 2), (103, false, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse2)
    (cert := [(0, true, 22), (1, true, 14), (4, true, 12), (6, true, 22), (9, true, 14), (10, true, 15), (11, true, 14), (13, true, 14), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 8), (18, true, 14), (19, true, 14), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 2), (27, true, 6), (28, true, 4), (29, true, 4), (31, true, 14), (32, true, 8), (33, true, 7), (34, true, 38), (35, true, 3), (36, true, 15), (37, true, 3), (38, true, 7), (40, true, 6), (41, true, 15), (42, true, 8), (43, true, 6), (45, true, 7), (46, true, 8), (47, true, 7), (48, true, 7), (49, true, 7), (50, true, 14), (53, true, 8), (54, true, 2), (55, true, 6), (56, true, 8), (57, true, 70), (58, true, 14), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 44), (70, true, 14), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 14), (80, true, 14), (82, true, 14), (83, true, 14), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 6), (88, true, 2), (89, true, 8), (90, true, 7), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (96, true, 22), (97, true, 8), (98, true, 22), (99, true, 14), (100, true, 8), (101, true, 28), (104, false, 70), (105, false, 38), (108, false, 8), (109, false, 8), (110, false, 8), (112, false, 8), (113, false, 50), (114, false, 44), (115, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
