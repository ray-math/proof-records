import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse18)
    (cert := [(0, true, 50), (1, true, 50), (3, true, 50), (4, true, 87), (6, true, 50), (8, true, 50), (9, true, 50), (10, true, 35), (11, true, 50), (13, true, 50), (14, true, 87), (15, true, 15), (17, true, 5), (19, true, 10), (20, true, 15), (22, true, 37), (24, true, 13), (25, true, 15), (28, true, 50), (29, true, 50), (32, true, 15), (33, true, 15), (35, true, 250), (36, true, 50), (38, true, 337), (39, true, 50), (40, true, 137), (41, true, 137), (42, true, 137), (43, true, 137), (44, true, 200), (47, true, 15), (48, true, 137), (49, true, 50), (53, true, 15), (55, true, 50), (58, true, 15), (60, true, 50), (61, true, 87), (62, true, 137), (63, true, 87), (64, true, 50), (67, true, 5), (69, true, 10), (71, true, 15), (72, true, 15), (76, true, 50), (79, true, 15), (83, true, 50), (84, true, 50), (86, true, 15), (88, true, 15), (90, true, 50), (92, true, 15), (94, true, 50), (95, true, 50), (96, true, 5), (97, true, 10), (99, true, 15), (100, true, 15), (103, true, 13), (104, true, 87), (105, true, 15), (106, true, 52), (108, true, 11), (109, true, 37), (111, true, 100), (113, true, 10), (115, true, 5), (116, true, 15), (117, true, 10), (120, true, 50), (121, true, 50), (123, true, 250), (124, true, 50), (125, true, 337), (126, true, 50), (127, true, 137), (128, true, 50), (129, false, 200), (130, true, 548), (131, true, 311)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse18)
    (cert := [(2, true, 126), (4, true, 126), (5, true, 126), (7, true, 126), (9, true, 126), (11, true, 126), (12, true, 126), (13, true, 28), (16, true, 54), (18, true, 18), (19, true, 36), (21, true, 54), (23, true, 98), (26, true, 54), (27, true, 98), (30, true, 98), (31, true, 54), (34, true, 54), (37, true, 770), (38, true, 126), (39, true, 126), (45, true, 126), (46, true, 54), (48, true, 770), (49, true, 126), (50, true, 126), (51, true, 644), (52, true, 18), (53, true, 36), (54, true, 70), (56, true, 28), (57, true, 54), (59, true, 98), (65, true, 98), (66, true, 36), (68, true, 18), (70, true, 36), (71, true, 18), (73, true, 54), (74, true, 56), (75, true, 28), (77, true, 14), (78, true, 36), (80, true, 18), (81, true, 28), (82, true, 70), (85, true, 98), (87, true, 54), (89, true, 54), (91, true, 98), (92, true, 54), (93, true, 98), (95, true, 98), (96, true, 54), (98, true, 54), (100, true, 54), (101, true, 126), (102, true, 98), (105, true, 54), (107, true, 28), (108, true, 56), (109, true, 126), (110, true, 14), (112, true, 224), (113, true, 36), (114, true, 18), (116, true, 44), (118, true, 10), (119, true, 9), (120, true, 126), (122, true, 126), (124, true, 770), (125, true, 126), (126, true, 126), (127, true, 770), (128, true, 252), (129, true, 126), (130, false, 644)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
