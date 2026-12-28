import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse22)
    (cert := [(0, true, 70), (2, true, 70), (4, true, 70), (5, true, 70), (8, true, 70), (10, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (18, true, 20), (19, true, 35), (20, true, 35), (21, true, 35), (22, true, 10), (23, true, 10), (25, true, 20), (26, true, 20), (28, true, 20), (29, true, 20), (31, true, 40), (32, true, 50), (34, true, 70), (35, true, 35), (36, true, 410), (37, true, 35), (38, true, 35), (42, true, 70), (44, true, 70), (45, true, 20), (46, true, 410), (49, true, 20), (51, true, 20), (53, true, 20), (54, true, 20), (55, true, 90), (59, true, 42), (60, true, 42), (61, true, 21), (62, true, 42), (63, true, 42), (64, true, 21), (65, true, 7), (66, true, 77), (69, true, 35), (70, true, 35), (71, true, 35), (72, true, 70), (75, true, 20), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 90), (83, true, 20), (85, true, 20), (87, true, 20), (88, true, 90), (92, true, 20), (93, true, 20), (95, true, 90), (100, true, 20), (103, true, 90), (105, true, 90), (109, true, 20), (110, true, 15), (112, true, 70), (114, true, 70), (116, true, 70), (117, true, 70), (118, true, 70), (119, true, 50), (122, true, 70), (123, false, 410), (126, true, 70), (127, true, 70), (128, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse22)
    (cert := [(0, true, 8), (1, true, 3), (3, true, 8), (6, true, 5), (7, true, 8), (9, true, 7), (10, true, 8), (11, true, 5), (12, true, 8), (13, true, 8), (14, true, 8), (17, true, 5), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 5), (24, true, 5), (26, true, 5), (27, true, 5), (29, true, 3), (30, true, 2), (31, true, 13), (33, true, 1), (34, true, 35), (35, true, 4), (36, true, 116), (37, true, 4), (38, true, 4), (39, true, 8), (40, true, 4), (41, true, 4), (42, true, 9), (43, true, 1), (44, true, 8), (45, true, 5), (47, true, 8), (48, true, 5), (50, true, 5), (52, true, 5), (54, true, 5), (55, true, 13), (56, true, 1), (57, true, 1), (58, true, 32), (61, true, 12), (64, true, 12), (67, true, 4), (68, true, 4), (71, true, 12), (73, true, 4), (74, true, 4), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 13), (80, true, 1), (81, true, 1), (82, true, 5), (84, true, 5), (86, true, 5), (88, true, 13), (89, true, 1), (90, true, 1), (91, true, 5), (93, true, 5), (94, true, 13), (96, true, 1), (97, true, 1), (98, true, 3), (99, true, 2), (101, true, 7), (102, true, 6), (104, true, 1), (105, true, 13), (106, true, 1), (107, true, 1), (108, true, 1), (109, true, 3), (111, true, 3), (113, true, 8), (115, true, 8), (116, true, 1), (117, true, 8), (118, true, 8), (119, true, 8), (120, true, 8), (121, false, 1), (122, true, 35), (123, false, 116), (124, true, 16), (125, false, 1), (126, true, 9), (127, true, 8), (128, true, 8), (129, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse22_subset r hr


end ProofLab.Erdos1011N41
