import ProofLab.Erdos1011N41S10A5L9R983J597T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R983J597t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R983J597t3_sparse1)
    (cert := [(0, true, 12), (2, true, 4), (3, true, 4), (6, true, 12), (8, true, 8), (10, true, 2), (11, true, 8), (12, true, 1), (13, true, 8), (14, true, 6), (15, true, 2), (16, true, 5), (17, true, 5), (18, true, 7), (19, true, 7), (20, true, 1), (21, true, 5), (22, true, 2), (24, true, 2), (25, true, 5), (26, true, 2), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 5), (32, true, 4), (33, true, 2), (35, true, 10), (36, true, 5), (37, true, 2), (38, true, 5), (39, true, 2), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 10), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 8), (50, true, 8), (51, true, 10), (53, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (72, true, 2), (75, true, 2), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 5), (92, true, 4), (93, true, 12), (94, true, 12), (95, true, 12), (96, true, 12), (97, true, 12), (98, true, 12), (99, true, 8), (100, true, 2), (101, true, 2), (102, false, 8), (103, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R983J597t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R983J597t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R983J597t3_sparse1)
    (cert := [(0, true, 4), (1, true, 12), (3, true, 8), (4, true, 4), (5, true, 2), (6, true, 8), (7, true, 4), (8, true, 12), (9, true, 6), (10, true, 10), (11, true, 12), (13, true, 12), (14, true, 10), (15, true, 2), (16, true, 7), (17, true, 7), (18, true, 9), (19, true, 9), (20, true, 3), (21, true, 6), (23, true, 2), (24, true, 2), (25, true, 7), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 8), (32, true, 7), (34, true, 2), (35, true, 14), (36, true, 7), (37, true, 2), (38, true, 7), (39, true, 2), (40, true, 7), (41, true, 7), (42, true, 7), (43, true, 14), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 12), (52, true, 14), (54, true, 2), (55, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (90, true, 2), (91, true, 7), (92, true, 8), (93, true, 16), (94, true, 16), (95, true, 14), (96, true, 16), (97, true, 2), (98, true, 16), (99, true, 12), (100, true, 2), (101, true, 2), (102, true, 12)])
    (bcert := [(236, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R983J597t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
