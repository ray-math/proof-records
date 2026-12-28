import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse19)
    (cert := [(0, true, 192), (3, true, 144), (4, true, 60), (5, true, 72), (7, true, 120), (8, true, 192), (9, true, 12), (10, true, 180), (11, true, 12), (14, true, 48), (15, true, 132), (16, true, 192), (17, true, 180), (18, true, 180), (19, true, 12), (21, true, 186), (24, true, 12), (25, true, 74), (26, true, 6), (27, true, 6), (29, true, 12), (31, true, 12), (34, true, 266), (36, true, 12), (38, true, 266), (39, true, 266), (42, true, 12), (44, true, 12), (45, true, 192), (46, true, 192), (47, true, 3570), (48, true, 192), (49, true, 192), (50, true, 12), (51, true, 3570), (52, true, 192), (53, true, 192), (55, true, 12), (56, true, 3378), (60, true, 266), (61, true, 12), (63, true, 266), (65, true, 266), (67, true, 12), (68, true, 12), (69, true, 12), (71, true, 192), (72, true, 74), (73, true, 12), (75, true, 192), (77, true, 74), (78, true, 116), (79, true, 118), (80, true, 32), (81, true, 12), (84, true, 12), (86, true, 192), (87, true, 74), (88, true, 12), (89, true, 192), (90, true, 72), (91, true, 2), (92, true, 76), (93, true, 190), (95, true, 12), (96, true, 12), (99, true, 12), (101, true, 532), (104, true, 12), (108, true, 532), (110, true, 532), (113, true, 12), (114, true, 12), (115, true, 121), (117, true, 192), (118, true, 192), (119, true, 120), (120, true, 192), (121, true, 192), (122, true, 3570), (123, true, 192), (124, true, 3570), (125, true, 192), (126, true, 192), (127, true, 192), (128, false, 3378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse19)
    (cert := [(0, true, 210), (1, true, 196), (2, true, 80), (3, true, 196), (4, true, 88), (6, true, 116), (7, true, 94), (9, true, 44), (10, true, 166), (11, true, 44), (12, true, 14), (13, true, 60), (15, true, 92), (16, true, 210), (17, true, 196), (18, true, 166), (20, true, 44), (22, true, 144), (23, true, 66), (27, true, 14), (28, true, 14), (30, true, 14), (32, true, 22), (33, true, 14), (35, true, 14), (37, true, 36), (40, true, 36), (41, true, 14), (43, true, 14), (45, true, 210), (46, true, 210), (47, true, 210), (48, true, 210), (49, true, 174), (50, true, 14), (51, true, 210), (52, true, 210), (53, true, 210), (54, true, 14), (57, true, 210), (58, true, 6), (59, true, 30), (61, true, 14), (62, true, 36), (64, true, 36), (66, true, 14), (68, true, 14), (70, true, 14), (72, true, 36), (74, true, 14), (76, true, 36), (78, true, 36), (82, true, 14), (83, true, 10), (85, true, 4), (86, true, 36), (88, true, 14), (90, true, 36), (93, true, 36), (94, true, 14), (97, true, 14), (98, true, 14), (100, true, 6), (102, true, 30), (103, true, 210), (104, true, 14), (105, true, 174), (106, true, 58), (107, true, 14), (109, true, 174), (111, true, 72), (112, true, 14), (114, true, 14), (115, true, 4), (116, true, 87), (117, true, 210), (118, true, 210), (119, true, 210), (120, true, 210), (121, true, 210), (122, true, 210), (123, true, 210), (124, true, 210), (125, true, 210), (126, true, 174), (127, true, 210), (128, true, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
