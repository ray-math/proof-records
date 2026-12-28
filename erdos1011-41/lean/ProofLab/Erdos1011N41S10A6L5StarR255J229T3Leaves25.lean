import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse25)
    (cert := [(0, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (7, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 20), (17, true, 35), (18, true, 35), (19, true, 35), (21, true, 20), (22, true, 20), (24, true, 20), (27, true, 20), (29, true, 20), (30, true, 30), (31, true, 30), (32, true, 30), (34, true, 70), (35, true, 35), (36, true, 380), (37, true, 35), (38, true, 35), (44, true, 70), (46, true, 70), (47, true, 20), (48, true, 440), (51, true, 20), (52, true, 20), (54, true, 20), (55, true, 20), (57, true, 90), (61, true, 42), (62, true, 42), (63, true, 21), (64, true, 35), (65, true, 35), (66, true, 35), (67, true, 70), (70, true, 42), (71, true, 42), (72, true, 21), (73, true, 7), (74, true, 77), (77, true, 20), (78, true, 20), (79, true, 20), (81, true, 20), (82, true, 90), (85, true, 20), (87, true, 20), (88, true, 20), (89, true, 90), (93, true, 20), (94, true, 20), (95, true, 90), (100, true, 20), (103, true, 90), (106, true, 90), (110, true, 20), (111, true, 15), (112, true, 70), (115, true, 50), (116, true, 70), (117, true, 70), (118, true, 70), (119, true, 70), (122, true, 70), (123, false, 380), (125, true, 70), (126, true, 70), (127, false, 440)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse25)
    (cert := [(0, true, 8), (1, true, 3), (2, true, 8), (4, true, 8), (6, true, 5), (8, true, 7), (9, true, 8), (10, true, 5), (11, true, 6), (12, true, 8), (16, true, 5), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 5), (23, true, 5), (24, true, 2), (25, true, 3), (26, true, 5), (28, true, 5), (30, true, 13), (33, true, 1), (34, true, 40), (35, true, 4), (36, true, 107), (37, true, 4), (38, true, 4), (39, true, 8), (40, true, 4), (41, true, 4), (42, true, 3), (43, true, 4), (44, true, 8), (45, true, 2), (46, true, 3), (47, true, 5), (49, true, 8), (50, true, 5), (52, true, 5), (53, true, 5), (55, true, 5), (56, true, 13), (58, true, 1), (59, true, 1), (60, true, 32), (63, true, 12), (64, true, 4), (66, true, 8), (68, true, 4), (69, true, 4), (72, true, 12), (75, true, 4), (76, true, 4), (77, true, 5), (78, true, 5), (80, true, 5), (81, true, 5), (82, true, 13), (83, true, 1), (84, true, 1), (85, true, 5), (86, true, 5), (88, true, 5), (89, true, 13), (90, true, 1), (91, true, 1), (92, true, 5), (94, true, 5), (95, true, 13), (96, true, 1), (97, true, 1), (98, true, 3), (99, true, 2), (101, true, 5), (102, true, 8), (104, true, 1), (105, true, 13), (107, true, 1), (108, true, 1), (109, true, 1), (110, true, 3), (113, true, 8), (114, true, 8), (115, true, 1), (116, true, 8), (117, true, 8), (118, true, 8), (119, true, 3), (120, true, 8), (121, false, 1), (122, true, 40), (123, false, 107), (124, true, 16), (125, true, 15), (126, true, 5), (127, true, 8), (128, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse25_subset r hr


end ProofLab.Erdos1011N41
