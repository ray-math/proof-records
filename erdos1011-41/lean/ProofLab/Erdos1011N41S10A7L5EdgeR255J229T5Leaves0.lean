import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse0)
    (cert := [(5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (12, true, 56), (18, true, 8), (19, true, 8), (29, true, 32), (30, true, 32), (32, true, 32), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (48, true, 32), (49, true, 472), (51, true, 32), (53, true, 32), (54, true, 80), (62, true, 64), (65, true, 36), (66, true, 60), (68, true, 9), (69, true, 9), (70, true, 78), (72, true, 33), (73, true, 41), (74, true, 56), (75, true, 10), (76, true, 13), (77, true, 93), (79, true, 27), (80, true, 91), (84, true, 64), (88, true, 64), (91, true, 64), (93, true, 8), (94, true, 8), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 8), (103, true, 64), (106, true, 128), (107, true, 8), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 32), (112, true, 32), (118, true, 8), (121, true, 8), (123, false, 80), (124, false, 472)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse0)
    (cert := [(0, true, 294), (1, true, 268), (2, true, 254), (3, true, 274), (4, true, 10), (5, true, 16), (6, true, 30), (7, true, 10), (8, true, 284), (9, true, 278), (10, true, 264), (11, true, 284), (13, true, 294), (14, true, 294), (15, true, 294), (16, true, 294), (17, true, 294), (18, true, 294), (19, true, 294), (20, true, 294), (21, true, 294), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 142), (30, true, 142), (31, true, 10), (32, true, 142), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (41, true, 71), (47, true, 10), (48, true, 142), (50, true, 284), (51, true, 142), (52, true, 10), (53, true, 142), (54, true, 56), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 71), (63, true, 4), (64, true, 6), (65, true, 142), (66, true, 198), (67, true, 86), (68, true, 142), (69, true, 142), (70, true, 142), (71, true, 10), (73, true, 284), (76, true, 152), (77, true, 208), (78, true, 66), (80, true, 284), (81, true, 10), (82, true, 10), (83, true, 71), (85, true, 10), (86, true, 10), (87, true, 71), (89, true, 10), (90, true, 71), (92, true, 10), (95, true, 71), (102, true, 71), (104, true, 142), (105, true, 213), (107, true, 10), (113, true, 71), (114, true, 71), (115, true, 16), (116, true, 30), (117, true, 10), (118, true, 284), (119, true, 284), (120, true, 284), (121, true, 284), (122, true, 10), (123, false, 56), (124, true, 284)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
