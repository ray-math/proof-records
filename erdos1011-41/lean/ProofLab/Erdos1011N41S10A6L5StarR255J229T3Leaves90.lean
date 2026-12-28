import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse90

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf180 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse90)
    (cert := [(0, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (19, true, 5), (20, true, 5), (22, true, 5), (30, true, 10), (32, true, 10), (33, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (40, true, 5), (41, true, 30), (44, true, 5), (45, true, 5), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (71, true, 10), (74, true, 6), (75, true, 6), (76, true, 3), (78, true, 6), (79, true, 6), (80, true, 3), (82, true, 1), (83, true, 11), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 10), (96, true, 10), (103, true, 10), (107, true, 10), (110, true, 10), (111, true, 10), (115, true, 5), (116, true, 10), (117, true, 10), (118, true, 10), (122, true, 10), (123, true, 10), (124, true, 10), (127, true, 60), (129, false, 30), (130, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse90_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf181 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse90)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (4, true, 17), (6, true, 30), (8, true, 38), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 6), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 15), (20, true, 15), (21, true, 8), (22, true, 15), (23, true, 6), (24, true, 2), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 30), (31, true, 8), (32, true, 38), (33, true, 38), (34, true, 38), (35, true, 38), (36, true, 38), (37, true, 38), (38, true, 38), (39, true, 412), (40, true, 15), (42, true, 30), (43, true, 8), (44, true, 15), (45, true, 15), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 4), (59, true, 4), (60, true, 8), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 38), (72, true, 8), (73, true, 8), (74, true, 15), (75, true, 23), (76, true, 7), (77, true, 8), (78, true, 15), (79, true, 23), (80, true, 7), (81, true, 8), (83, true, 21), (84, true, 9), (85, true, 23), (86, true, 15), (87, true, 7), (88, true, 30), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 38), (97, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 38), (104, true, 8), (105, true, 8), (106, true, 38), (108, true, 8), (109, true, 38), (112, true, 14), (113, true, 6), (114, true, 10), (115, true, 15), (117, true, 30), (119, true, 38), (120, true, 8), (121, true, 38), (122, true, 38), (123, true, 38), (124, true, 38), (125, true, 30), (126, true, 8), (127, true, 266), (128, false, 412), (129, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse90_subset r hr


end ProofLab.Erdos1011N41
