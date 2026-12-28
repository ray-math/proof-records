import ProofLab.Erdos1011N41S10A5L7R447J405T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse3)
    (cert := [(0, true, 13), (4, true, 18), (7, true, 24), (8, true, 29), (11, true, 24), (13, true, 24), (15, true, 24), (16, true, 7), (19, true, 5), (20, true, 13), (21, true, 13), (22, true, 2), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 3), (27, true, 2), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 16), (35, true, 1), (36, true, 4), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 81), (41, true, 88), (42, true, 64), (43, true, 16), (45, true, 24), (46, true, 13), (48, true, 13), (49, true, 2), (50, true, 13), (51, true, 5), (52, true, 2), (53, true, 5), (54, true, 5), (55, true, 2), (56, true, 5), (57, true, 2), (58, true, 16), (59, true, 16), (60, true, 5), (61, true, 16), (62, true, 16), (63, true, 5), (65, true, 7), (67, true, 19), (69, true, 16), (70, true, 5), (71, true, 4), (72, true, 1), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 4), (78, true, 1), (79, true, 5), (80, true, 16), (82, true, 16), (83, true, 5), (84, true, 5), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 16), (93, true, 8), (94, true, 8), (96, true, 16), (98, true, 8), (99, true, 8), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 1), (104, true, 4), (105, true, 1), (106, true, 4), (107, true, 16), (109, true, 16), (112, true, 1), (113, true, 7), (114, true, 4), (115, true, 29), (116, true, 29), (117, true, 29), (118, true, 93), (119, true, 93), (120, true, 29), (121, true, 29), (122, true, 93), (123, true, 24), (124, true, 5), (127, true, 169), (128, true, 24), (129, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse3)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (5, true, 20), (6, true, 20), (9, true, 15), (10, true, 20), (12, true, 5), (13, true, 5), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 10), (20, true, 15), (21, true, 15), (33, true, 20), (34, true, 10), (43, true, 20), (44, true, 10), (45, true, 20), (46, true, 15), (47, true, 195), (48, true, 15), (50, true, 15), (58, true, 7), (59, true, 17), (60, true, 21), (61, true, 17), (62, true, 17), (63, true, 11), (64, true, 12), (65, true, 32), (66, true, 10), (68, true, 30), (81, true, 30), (82, true, 30), (92, true, 30), (93, true, 30), (95, true, 20), (96, true, 10), (97, true, 30), (108, true, 30), (110, true, 20), (111, true, 10), (113, true, 15), (116, true, 20), (123, true, 20), (128, true, 20), (130, false, 195)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
