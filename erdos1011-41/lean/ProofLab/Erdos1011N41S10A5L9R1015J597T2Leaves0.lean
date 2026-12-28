import ProofLab.Erdos1011N41S10A5L9R1015J597T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse0)
    (cert := [(0, true, 96), (1, true, 20), (2, true, 96), (3, true, 32), (4, true, 38), (5, true, 80), (6, true, 32), (7, true, 16), (8, true, 48), (9, true, 32), (10, true, 18), (11, true, 50), (12, true, 50), (14, true, 50), (15, true, 8), (16, true, 16), (17, true, 50), (18, true, 8), (20, true, 2), (21, true, 48), (22, true, 96), (23, true, 48), (24, true, 32), (27, true, 32), (28, true, 22), (29, true, 28), (30, true, 16), (31, true, 30), (33, true, 20), (34, true, 50), (35, true, 44), (36, true, 6), (37, true, 16), (38, true, 32), (40, true, 50), (41, true, 36), (42, true, 14), (44, true, 8), (45, true, 8), (47, true, 16), (48, true, 256), (49, true, 8), (50, true, 344), (51, true, 16), (54, true, 8), (55, true, 16), (56, true, 24), (57, true, 16), (58, true, 50), (59, true, 48), (60, true, 8), (61, true, 8), (62, true, 32), (63, true, 48), (64, true, 32), (65, true, 32), (66, true, 48), (67, true, 32), (68, true, 32), (69, true, 16), (71, true, 16), (72, true, 32), (73, true, 16), (74, true, 24), (75, true, 24), (76, true, 16), (77, true, 32), (78, true, 32), (79, true, 32), (80, true, 24), (81, true, 24), (82, true, 16), (83, true, 24), (84, true, 24), (85, true, 16), (86, true, 25), (87, true, 96), (88, true, 80), (89, true, 96), (90, true, 30), (91, true, 96), (92, true, 96), (93, true, 80), (94, true, 32), (96, true, 8), (98, true, 8), (99, true, 16), (100, true, 8), (101, true, 16), (102, true, 16), (103, true, 8), (104, true, 8), (105, true, 16), (106, true, 16), (107, true, 16), (108, true, 16), (109, true, 16), (110, true, 16), (111, true, 16), (112, true, 16), (113, true, 16), (114, true, 8), (115, true, 8), (116, false, 96), (117, false, 256), (118, false, 344), (119, false, 32)])
    (bcert := [(1132, false, 16), (1133, false, 16), (1134, false, 16), (1164, false, 16), (1165, false, 8), (1166, false, 16), (1196, false, 16), (1260, false, 16), (1262, false, 16), (1292, false, 16), (1294, false, 16), (1388, false, 16), (1390, false, 16), (1420, false, 16), (1422, false, 16), (1644, false, 16), (1645, false, 16), (1676, false, 8), (1677, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse0)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (4, true, 1), (5, true, 4), (6, true, 2), (7, true, 3), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 2), (17, true, 2), (19, true, 1), (21, true, 2), (22, true, 2), (23, true, 1), (25, true, 2), (26, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (34, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (39, true, 2), (40, true, 2), (41, true, 2), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (48, true, 7), (50, true, 13), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (66, true, 1), (69, true, 1), (70, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 2), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 2), (95, true, 1), (97, true, 1), (116, false, 2), (117, false, 7), (118, false, 13), (119, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
