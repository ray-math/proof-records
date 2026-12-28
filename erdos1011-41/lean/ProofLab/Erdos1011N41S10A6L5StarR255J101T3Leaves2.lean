import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse2)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 22), (12, true, 4), (13, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (37, true, 22), (41, true, 4), (51, true, 118), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 38), (59, true, 4), (61, true, 18), (62, true, 4), (64, true, 4), (77, true, 132), (83, true, 30), (86, true, 30), (88, true, 8), (89, true, 30), (90, true, 4), (91, true, 4), (93, true, 22), (97, true, 22), (101, true, 22), (102, true, 4), (103, true, 18), (104, true, 48), (111, true, 30), (113, true, 8), (115, true, 8), (118, true, 4), (119, true, 4), (120, true, 4), (121, true, 4), (130, true, 4), (132, true, 9), (134, true, 4), (135, true, 4), (138, true, 4), (139, true, 4), (142, true, 118), (143, true, 4), (144, false, 42), (147, true, 4), (149, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse2)
    (cert := [(0, true, 20), (1, true, 18), (2, true, 18), (3, true, 2), (6, true, 18), (7, true, 10), (8, true, 18), (9, true, 18), (10, true, 8), (12, true, 18), (13, true, 18), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 4), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 4), (53, true, 20), (54, true, 4), (55, true, 78), (56, true, 2), (57, true, 20), (58, true, 2), (59, true, 20), (60, true, 2), (63, true, 2), (64, true, 4), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (78, true, 18), (79, true, 20), (80, true, 18), (81, true, 8), (82, true, 14), (84, true, 16), (85, true, 6), (87, true, 8), (89, true, 24), (90, true, 10), (92, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (105, true, 18), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 8), (110, true, 14), (112, true, 8), (114, true, 8), (116, true, 2), (117, true, 2), (120, true, 10), (121, true, 6), (122, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (131, true, 4), (133, true, 5), (134, true, 20), (135, true, 20), (136, true, 20), (137, true, 20), (138, true, 20), (139, true, 18), (140, true, 2), (141, false, 2), (143, true, 20), (144, false, 82), (146, true, 20), (147, true, 20), (149, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
