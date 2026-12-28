import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse0)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 5), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 10), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (28, true, 15), (29, true, 15), (31, true, 15), (38, true, 10), (39, true, 20), (41, true, 15), (42, true, 205), (45, true, 15), (47, true, 15), (55, true, 30), (57, true, 26), (58, true, 19), (60, true, 26), (61, true, 19), (64, true, 21), (65, true, 41), (66, true, 3), (67, true, 7), (68, true, 4), (70, true, 41), (72, true, 20), (73, true, 4), (74, true, 1), (75, true, 5), (79, true, 30), (83, true, 30), (86, true, 30), (88, true, 10), (89, true, 20), (91, true, 30), (93, true, 60), (94, true, 15), (95, true, 15), (99, true, 15), (100, true, 20), (101, true, 20), (103, true, 20), (104, true, 15), (106, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse0)
    (cert := [(0, true, 2175), (1, true, 310), (2, true, 310), (4, true, 5), (6, true, 310), (7, true, 310), (8, true, 310), (9, true, 310), (10, true, 310), (12, true, 315), (13, true, 315), (14, true, 315), (15, true, 315), (16, true, 315), (17, true, 315), (18, true, 315), (19, true, 315), (20, true, 315), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 155), (29, true, 155), (30, true, 5), (31, true, 155), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 310), (40, true, 5), (41, true, 155), (43, true, 2030), (44, true, 1860), (45, true, 155), (46, true, 5), (47, true, 155), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 310), (56, true, 5), (57, true, 183), (58, true, 183), (59, true, 99), (60, true, 155), (61, true, 155), (62, true, 155), (63, true, 5), (65, true, 310), (68, true, 188), (69, true, 188), (70, true, 89), (71, true, 28), (72, true, 338), (76, true, 5), (77, true, 5), (78, true, 310), (80, true, 5), (81, true, 5), (82, true, 310), (84, true, 5), (85, true, 310), (87, true, 5), (89, true, 310), (90, true, 310), (92, true, 620), (94, true, 160), (95, true, 140), (96, true, 5), (97, true, 5), (98, true, 5), (99, true, 155), (101, true, 310), (102, true, 310), (103, true, 310), (104, true, 310), (105, true, 5), (106, true, 2030), (107, false, 1860)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
