import ProofLab.Erdos1011N41S9A5L5R253J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse1)
    (cert := [(1, true, 1), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 5), (9, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (19, true, 1), (38, true, 1), (39, true, 1), (43, true, 3), (44, true, 1), (47, true, 3), (48, true, 9), (50, true, 4), (53, true, 4), (64, true, 1), (65, true, 1), (69, true, 1), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (114, true, 1), (116, true, 1), (117, true, 1), (123, false, 4), (124, true, 1), (125, false, 4), (126, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse1)
    (cert := [(0, true, 254), (3, true, 62), (4, true, 51), (7, true, 230), (8, true, 206), (9, true, 206), (10, true, 24), (13, true, 103), (14, true, 103), (15, true, 24), (16, true, 24), (17, true, 46), (18, true, 24), (19, true, 103), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 24), (25, true, 14), (26, true, 10), (27, true, 24), (28, true, 24), (29, true, 24), (30, true, 24), (31, true, 24), (32, true, 24), (33, true, 24), (34, true, 10), (35, true, 14), (36, true, 24), (37, true, 24), (38, true, 230), (39, true, 103), (40, true, 24), (41, true, 76), (42, true, 130), (43, true, 127), (44, true, 103), (45, true, 151), (46, true, 31), (47, true, 151), (49, true, 46), (51, true, 24), (52, true, 24), (54, true, 24), (55, true, 230), (56, true, 46), (57, true, 24), (58, true, 24), (59, true, 24), (60, true, 46), (61, true, 8), (62, true, 38), (63, true, 46), (64, true, 138), (65, true, 138), (66, true, 24), (67, true, 24), (68, true, 24), (69, true, 103), (70, true, 24), (72, true, 127), (73, true, 79), (74, true, 127), (75, true, 24), (76, true, 24), (77, true, 24), (78, true, 14), (79, true, 192), (81, true, 206), (83, true, 24), (84, true, 24), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 24), (89, true, 24), (90, true, 24), (91, true, 6), (92, true, 18), (93, true, 24), (94, true, 24), (95, true, 24), (96, true, 24), (97, true, 24), (98, true, 24), (99, true, 24), (100, true, 24), (101, true, 24), (102, true, 24), (103, true, 24), (104, true, 24), (105, true, 24), (106, true, 24), (107, true, 24), (108, true, 24), (109, true, 24), (110, true, 24), (111, true, 24), (112, true, 24), (113, true, 46), (114, true, 57), (115, true, 12), (116, true, 254), (117, true, 254), (118, true, 254), (119, true, 254), (120, true, 208), (121, true, 230), (122, true, 24), (123, false, 24), (124, true, 230), (125, true, 254)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
