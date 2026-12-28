import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse18)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (6, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 70), (19, true, 20), (20, true, 35), (21, true, 35), (24, true, 35), (26, true, 10), (27, true, 10), (29, true, 20), (30, true, 20), (32, true, 20), (33, true, 20), (35, true, 40), (36, true, 50), (39, true, 70), (40, true, 35), (41, true, 410), (42, true, 35), (45, true, 35), (47, true, 70), (48, true, 70), (49, true, 20), (50, true, 410), (53, true, 20), (55, true, 20), (57, true, 20), (58, true, 20), (59, true, 90), (63, true, 42), (64, true, 42), (65, true, 21), (66, true, 42), (67, true, 42), (68, true, 21), (69, true, 7), (70, true, 77), (72, true, 35), (73, true, 35), (74, true, 35), (75, true, 70), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 90), (85, true, 20), (87, true, 20), (89, true, 20), (90, true, 90), (95, true, 20), (96, true, 20), (98, true, 90), (103, true, 20), (106, true, 90), (108, true, 90), (115, true, 20), (116, true, 15), (118, true, 70), (120, true, 70), (122, true, 70), (123, true, 70), (124, true, 70), (125, true, 50), (128, true, 70), (129, false, 410), (132, true, 70), (133, true, 70), (134, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse18)
    (cert := [(0, true, 96), (4, true, 96), (5, true, 26), (7, true, 36), (8, true, 276), (9, true, 70), (10, true, 96), (11, true, 14), (12, true, 96), (13, true, 26), (15, true, 82), (18, true, 70), (20, true, 72), (21, true, 72), (22, true, 24), (23, true, 24), (24, true, 72), (25, true, 48), (26, true, 70), (28, true, 70), (30, true, 70), (31, true, 70), (33, true, 26), (34, true, 44), (35, true, 166), (37, true, 32), (38, true, 14), (39, true, 554), (40, true, 72), (41, true, 1894), (42, true, 72), (43, true, 24), (44, true, 24), (45, true, 372), (46, true, 276), (47, true, 96), (48, true, 96), (49, true, 70), (51, true, 96), (52, true, 70), (54, true, 70), (56, true, 70), (58, true, 70), (59, true, 166), (60, true, 46), (61, true, 46), (62, true, 528), (65, true, 168), (68, true, 168), (71, true, 144), (72, true, 24), (74, true, 144), (75, true, 144), (76, true, 70), (77, true, 70), (78, true, 70), (79, true, 70), (80, true, 166), (81, true, 18), (82, true, 28), (83, true, 46), (84, true, 70), (86, true, 70), (88, true, 70), (90, true, 166), (91, true, 46), (92, true, 46), (93, true, 20), (94, true, 50), (96, true, 70), (97, true, 166), (99, true, 46), (100, true, 46), (101, true, 26), (102, true, 44), (104, true, 158), (105, true, 8), (107, true, 46), (108, true, 166), (109, true, 42), (110, true, 4), (111, true, 46), (112, true, 11), (113, true, 13), (114, true, 24), (117, true, 96), (118, true, 96), (119, true, 96), (121, true, 96), (122, true, 60), (123, true, 96), (124, true, 96), (125, true, 96), (126, true, 96), (127, false, 46), (128, true, 554), (129, false, 1894), (130, false, 324), (131, true, 300), (132, true, 96), (133, true, 96), (134, true, 96), (135, false, 528)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse18_subset r hr


end ProofLab.Erdos1011N41
