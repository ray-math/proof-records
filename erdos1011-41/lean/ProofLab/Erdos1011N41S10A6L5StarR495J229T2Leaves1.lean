import ProofLab.Erdos1011N41S10A6L5StarR495J229T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R495J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R495J229t2_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (18, true, 10), (19, true, 10), (28, true, 10), (29, true, 10), (53, true, 10), (55, true, 20), (58, true, 10), (59, true, 12), (60, true, 8), (80, true, 10), (85, true, 10), (88, true, 10), (89, true, 6), (90, true, 4), (91, true, 10), (93, true, 10), (94, true, 12), (96, true, 8), (97, true, 12), (98, true, 6), (99, true, 22), (100, true, 4), (121, true, 5), (125, true, 10), (126, true, 10), (127, true, 10), (129, true, 10), (130, true, 10), (131, true, 10), (132, true, 10), (137, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R495J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R495J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R495J229t2_sparse1)
    (cert := [(0, true, 106), (1, true, 18), (2, true, 58), (3, true, 48), (7, true, 98), (8, true, 2), (9, true, 98), (10, true, 98), (11, true, 98), (12, true, 56), (13, true, 42), (14, true, 58), (15, true, 30), (16, true, 68), (17, true, 40), (19, true, 49), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 49), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 2), (47, true, 6), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 98), (53, true, 49), (54, true, 98), (56, true, 98), (57, true, 8), (59, true, 57), (60, true, 57), (61, true, 33), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 2), (66, true, 6), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 8), (79, true, 8), (81, true, 98), (82, true, 8), (83, true, 8), (84, true, 8), (86, true, 42), (87, true, 56), (88, true, 49), (92, true, 8), (94, true, 57), (95, true, 33), (96, true, 57), (98, true, 58), (99, true, 40), (101, true, 8), (102, true, 8), (103, true, 8), (104, true, 4), (105, true, 4), (106, true, 8), (107, true, 8), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 8), (112, true, 8), (113, true, 8), (114, true, 8), (115, true, 8), (116, true, 8), (117, true, 8), (118, true, 8), (119, true, 8), (120, true, 8), (122, true, 49), (123, true, 88), (124, true, 48), (125, true, 106), (126, true, 106), (127, true, 106), (128, true, 104), (129, true, 106), (130, true, 106), (131, true, 106), (132, true, 98), (133, true, 8), (134, false, 8), (135, true, 98), (136, true, 98), (137, true, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R495J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
