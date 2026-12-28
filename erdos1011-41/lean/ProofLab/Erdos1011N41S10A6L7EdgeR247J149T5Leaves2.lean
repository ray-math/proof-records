import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T5Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse2)
    (cert := [(0, true, 33), (1, true, 3), (4, true, 33), (5, true, 24), (6, true, 27), (7, true, 9), (8, true, 3), (9, true, 33), (10, true, 8), (11, true, 3), (12, true, 33), (14, true, 30), (15, true, 30), (16, true, 33), (17, true, 33), (18, true, 33), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 15), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 12), (35, true, 3), (36, true, 15), (37, true, 3), (38, true, 3), (39, true, 3), (41, true, 10), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 20), (48, true, 57), (49, true, 3), (50, true, 15), (51, true, 30), (52, true, 3), (53, true, 3), (54, true, 27), (57, true, 3), (58, true, 15), (59, true, 3), (60, true, 33), (61, true, 15), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 10), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 15), (74, true, 3), (75, true, 15), (77, true, 30), (78, true, 3), (79, true, 10), (81, true, 15), (82, true, 3), (83, true, 3), (84, true, 3), (86, true, 18), (87, true, 27), (88, true, 3), (89, true, 15), (90, true, 15), (91, true, 27), (92, true, 3), (94, true, 3), (96, true, 10), (97, true, 13), (99, true, 10), (101, true, 3), (102, true, 10), (104, true, 30), (106, true, 10), (107, true, 3), (108, true, 3), (109, true, 3), (110, true, 3), (111, true, 3), (112, true, 5), (113, true, 10), (114, true, 33), (115, true, 27), (116, true, 22), (117, true, 30), (118, true, 30), (119, true, 3), (121, true, 20), (122, false, 30), (123, true, 33), (124, true, 57), (125, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse2)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (9, true, 14), (12, true, 14), (13, true, 8), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (28, true, 7), (34, true, 7), (36, true, 7), (40, true, 6), (47, true, 14), (50, true, 7), (55, true, 14), (56, true, 14), (58, true, 7), (62, true, 7), (67, true, 6), (73, true, 7), (75, true, 7), (76, true, 14), (79, true, 6), (80, true, 7), (85, true, 14), (87, true, 7), (89, true, 7), (90, true, 14), (93, true, 7), (95, true, 6), (97, true, 6), (98, true, 2), (100, true, 4), (102, true, 2), (103, true, 4), (105, true, 8), (106, true, 12), (112, true, 3), (113, true, 4), (116, true, 14), (117, true, 6), (121, true, 14), (122, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
