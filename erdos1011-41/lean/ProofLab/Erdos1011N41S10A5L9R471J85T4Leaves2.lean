import ProofLab.Erdos1011N41S10A5L9R471J85T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse2)
    (cert := [(0, true, 75), (1, true, 33), (2, true, 5), (5, true, 71), (7, true, 15), (9, true, 28), (10, true, 14), (11, true, 21), (12, true, 59), (13, true, 80), (14, true, 43), (15, true, 80), (16, true, 75), (17, true, 57), (18, true, 71), (19, true, 66), (21, true, 5), (23, true, 33), (25, true, 9), (26, true, 2), (27, true, 3), (30, true, 5), (31, true, 9), (32, true, 5), (33, true, 5), (34, true, 9), (35, true, 9), (36, true, 14), (37, true, 33), (38, true, 9), (39, true, 9), (40, true, 138), (41, true, 63), (42, true, 33), (43, true, 14), (44, true, 5), (45, true, 14), (46, true, 14), (47, true, 66), (48, true, 71), (49, true, 5), (51, true, 33), (53, true, 71), (54, true, 9), (56, true, 5), (57, true, 33), (58, true, 5), (60, true, 5), (62, true, 20), (63, true, 66), (64, true, 13), (65, true, 14), (68, true, 5), (69, true, 5), (71, true, 14), (73, true, 14), (76, true, 66), (77, true, 14), (78, true, 9), (79, true, 14), (80, true, 24), (81, true, 9), (82, true, 14), (83, true, 9), (84, true, 14), (85, true, 9), (86, true, 9), (87, true, 9), (88, true, 5), (90, true, 33), (91, true, 14), (92, true, 9), (93, true, 14), (94, true, 14), (96, true, 19), (97, true, 66), (98, true, 14), (100, true, 33), (101, true, 9), (102, true, 33), (104, true, 42), (106, true, 10), (107, true, 47), (108, true, 14), (109, true, 5), (110, true, 14), (111, true, 14), (113, true, 33), (114, true, 70), (115, true, 80), (116, true, 75), (117, true, 66), (118, true, 9), (119, true, 5), (120, false, 63), (121, true, 138), (122, true, 66), (123, true, 71), (125, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse2)
    (cert := [(0, true, 3), (3, true, 2), (4, true, 1), (6, true, 3), (8, true, 3), (12, true, 3), (14, true, 3), (16, true, 3), (17, true, 3), (19, true, 3), (20, true, 1), (22, true, 1), (24, true, 1), (28, true, 3), (29, true, 1), (37, true, 2), (42, true, 2), (47, true, 2), (48, true, 3), (50, true, 2), (52, true, 17), (55, true, 4), (57, true, 2), (58, true, 1), (59, true, 3), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 3), (64, true, 2), (66, true, 1), (67, true, 3), (69, true, 1), (70, true, 3), (72, true, 4), (74, true, 4), (75, true, 8), (81, true, 2), (89, true, 2), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 3), (99, true, 1), (100, true, 1), (102, true, 2), (103, true, 2), (105, true, 3), (107, true, 1), (112, true, 2), (117, true, 2), (122, true, 2), (123, true, 3), (125, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
