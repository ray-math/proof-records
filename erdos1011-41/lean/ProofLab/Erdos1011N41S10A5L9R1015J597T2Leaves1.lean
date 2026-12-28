import ProofLab.Erdos1011N41S10A5L9R1015J597T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse1)
    (cert := [(0, true, 3), (3, true, 1), (4, true, 3), (8, true, 2), (9, true, 4), (11, true, 6), (12, true, 4), (13, true, 3), (14, true, 4), (15, true, 3), (16, true, 4), (17, true, 4), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 4), (22, true, 1), (23, true, 4), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (30, true, 1), (31, true, 2), (33, true, 1), (35, true, 4), (38, true, 4), (39, true, 4), (40, true, 1), (41, true, 1), (43, true, 4), (44, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (52, true, 1), (54, true, 1), (55, true, 4), (57, true, 4), (59, true, 4), (61, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (67, true, 1), (69, true, 1), (70, true, 1), (72, true, 1), (74, true, 1), (75, true, 1), (77, true, 1), (78, true, 1), (80, true, 1), (82, true, 1), (84, true, 1), (85, true, 1), (87, true, 1), (89, true, 1), (90, true, 1), (92, true, 1), (93, true, 1), (95, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 2), (102, true, 6), (103, true, 6), (104, true, 6), (105, true, 6), (106, true, 6), (107, true, 6), (108, true, 6), (109, true, 4), (110, true, 1), (111, true, 1), (113, false, 4), (114, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse1)
    (cert := [(0, true, 8), (1, true, 1), (2, true, 2), (5, true, 4), (6, true, 5), (7, true, 3), (8, true, 8), (9, true, 6), (10, true, 3), (11, true, 5), (12, true, 6), (14, true, 6), (15, true, 5), (16, true, 6), (17, true, 6), (19, true, 6), (21, true, 6), (22, true, 1), (23, true, 6), (24, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 4), (32, true, 1), (34, true, 2), (36, true, 1), (37, true, 3), (38, true, 6), (39, true, 6), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 5), (45, true, 2), (46, true, 1), (47, true, 1), (48, true, 2), (49, true, 1), (50, true, 1), (51, true, 1), (53, true, 1), (56, true, 6), (58, true, 1), (60, true, 5), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (71, true, 1), (73, true, 1), (74, true, 1), (76, true, 1), (77, true, 1), (79, true, 1), (81, true, 1), (83, true, 1), (84, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (91, true, 1), (92, true, 1), (94, true, 1), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 3), (102, true, 3), (104, true, 8), (105, true, 8), (106, true, 3), (107, true, 8), (108, true, 8), (109, true, 3), (110, true, 1), (111, true, 1), (113, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
