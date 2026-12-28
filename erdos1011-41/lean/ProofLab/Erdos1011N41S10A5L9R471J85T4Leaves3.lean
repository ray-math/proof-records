import ProofLab.Erdos1011N41S10A5L9R471J85T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse3)
    (cert := [(0, true, 75), (1, true, 33), (3, true, 5), (4, true, 71), (6, true, 15), (8, true, 28), (10, true, 14), (11, true, 21), (12, true, 59), (13, true, 80), (14, true, 43), (15, true, 80), (16, true, 75), (17, true, 57), (18, true, 71), (19, true, 66), (21, true, 5), (22, true, 33), (23, true, 9), (24, true, 2), (25, true, 3), (29, true, 5), (30, true, 9), (31, true, 5), (32, true, 5), (33, true, 9), (34, true, 9), (35, true, 14), (36, true, 33), (37, true, 9), (38, true, 9), (39, true, 138), (40, true, 63), (42, true, 33), (44, true, 14), (45, true, 5), (46, true, 14), (47, true, 14), (49, true, 66), (50, true, 71), (51, true, 5), (53, true, 33), (54, true, 71), (55, true, 9), (57, true, 5), (58, true, 33), (60, true, 5), (63, true, 5), (65, true, 20), (66, true, 66), (69, true, 13), (70, true, 14), (72, true, 5), (73, true, 5), (76, true, 14), (78, true, 14), (83, true, 66), (84, true, 14), (85, true, 9), (86, true, 14), (87, true, 24), (88, true, 9), (90, true, 14), (91, true, 9), (92, true, 14), (93, true, 9), (94, true, 9), (95, true, 9), (96, true, 5), (97, true, 33), (99, true, 14), (100, true, 9), (101, true, 14), (102, true, 14), (105, true, 19), (106, true, 66), (107, true, 14), (108, true, 33), (110, true, 9), (111, true, 33), (112, true, 42), (115, true, 10), (116, true, 47), (117, true, 14), (118, true, 5), (119, true, 14), (120, true, 14), (122, true, 33), (124, true, 70), (125, true, 80), (126, true, 75), (127, true, 66), (128, true, 9), (129, true, 5), (130, false, 63), (131, true, 138), (132, true, 66), (133, true, 71), (135, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse3)
    (cert := [(2, true, 10), (4, true, 9), (5, true, 1), (7, true, 10), (9, true, 9), (13, true, 9), (14, true, 10), (17, true, 10), (19, true, 10), (20, true, 20), (22, true, 1), (26, true, 10), (27, true, 10), (28, true, 10), (36, true, 1), (41, true, 10), (43, true, 1), (48, true, 190), (52, true, 1), (56, true, 30), (59, true, 1), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 20), (66, true, 9), (67, true, 10), (68, true, 2), (69, true, 10), (71, true, 30), (74, true, 20), (75, true, 10), (77, true, 30), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 60), (89, true, 1), (98, true, 1), (102, true, 9), (103, true, 4), (104, true, 10), (106, true, 8), (109, true, 1), (111, true, 1), (112, true, 10), (113, true, 4), (114, true, 9), (116, true, 8), (121, true, 1), (123, true, 14), (124, true, 10), (127, true, 10), (130, true, 10), (132, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
