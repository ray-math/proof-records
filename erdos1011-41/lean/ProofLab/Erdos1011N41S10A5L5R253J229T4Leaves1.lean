import ProofLab.Erdos1011N41S10A5L5R253J229T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t4_sparse1)
    (cert := [(0, true, 20), (1, true, 13), (3, true, 20), (5, true, 12), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 7), (12, true, 4), (13, true, 16), (15, true, 20), (17, true, 4), (18, true, 3), (21, true, 7), (23, true, 7), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 7), (31, true, 7), (32, true, 7), (34, true, 12), (35, true, 8), (36, true, 20), (37, true, 7), (38, true, 7), (39, true, 7), (43, true, 7), (45, true, 6), (46, true, 1), (48, true, 7), (50, true, 20), (51, true, 4), (52, true, 12), (54, true, 8), (55, true, 24), (57, true, 20), (60, true, 16), (61, true, 20), (63, true, 4), (64, true, 7), (65, true, 5), (66, true, 2), (68, true, 1), (70, true, 6), (72, true, 7), (73, true, 7), (75, true, 2), (77, true, 5), (78, true, 7), (80, true, 7), (83, true, 7), (85, true, 6), (86, true, 1), (88, true, 7), (89, true, 3), (90, true, 4), (92, true, 7), (94, true, 7), (95, true, 3), (96, true, 7), (97, true, 20), (98, true, 20), (99, true, 13), (100, true, 20), (101, true, 8), (102, true, 20), (103, true, 20), (104, true, 20), (107, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t4_sparse1)
    (cert := [(2, true, 20), (4, true, 6), (5, true, 19), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (11, true, 7), (13, true, 20), (14, true, 4), (16, true, 16), (19, true, 7), (20, true, 6), (22, true, 1), (23, true, 7), (24, true, 20), (25, true, 20), (26, true, 20), (30, true, 7), (31, true, 7), (33, true, 7), (34, true, 20), (36, true, 20), (37, true, 7), (38, true, 7), (40, true, 6), (41, true, 1), (42, true, 2), (44, true, 5), (45, true, 6), (46, true, 1), (47, true, 7), (49, true, 20), (53, true, 24), (56, true, 16), (57, true, 12), (58, true, 8), (59, true, 4), (60, true, 24), (61, true, 8), (62, true, 12), (64, true, 7), (67, true, 7), (68, true, 4), (69, true, 3), (71, true, 7), (73, true, 6), (74, true, 1), (76, true, 7), (79, true, 7), (80, true, 7), (81, true, 2), (82, true, 5), (84, true, 7), (87, true, 7), (91, true, 7), (93, true, 7), (94, true, 7), (95, true, 3), (96, true, 20), (97, true, 20), (98, true, 20), (99, true, 14), (100, true, 20), (101, true, 1), (102, true, 20), (103, true, 20), (104, true, 13), (105, true, 20), (106, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
