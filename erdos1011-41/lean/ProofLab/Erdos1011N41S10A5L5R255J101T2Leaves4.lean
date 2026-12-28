import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse4)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 8), (8, true, 2), (9, true, 10), (10, true, 10), (11, true, 2), (12, true, 10), (13, true, 10), (28, true, 5), (29, true, 5), (30, true, 5), (35, true, 8), (39, true, 5), (51, true, 5), (52, true, 5), (54, true, 5), (64, true, 8), (68, true, 74), (69, true, 74), (79, true, 15), (80, true, 5), (81, true, 5), (82, true, 5), (85, true, 10), (86, true, 5), (87, true, 10), (88, true, 10), (89, true, 69), (90, true, 54), (91, true, 5), (92, true, 49), (94, true, 2), (95, true, 2), (96, true, 4), (101, true, 8), (105, true, 8), (106, true, 6), (107, true, 2), (109, true, 15), (111, true, 64), (115, true, 10), (116, true, 5), (117, true, 8), (118, true, 2), (120, true, 5), (124, true, 3), (125, true, 2), (128, true, 10), (129, true, 10), (131, true, 10), (132, true, 10), (134, false, 74), (135, true, 177), (136, true, 69), (137, true, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse4)
    (cert := [(0, true, 10), (4, true, 10), (11, true, 10), (14, true, 40), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 160), (53, true, 180), (55, true, 10), (56, true, 40), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 40), (65, true, 10), (66, true, 10), (67, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 15), (79, true, 25), (80, true, 6), (81, true, 16), (82, true, 18), (83, true, 3), (84, true, 3), (86, true, 50), (88, true, 10), (93, true, 10), (94, true, 40), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 40), (102, true, 10), (103, true, 10), (104, true, 10), (105, true, 40), (106, true, 40), (108, true, 10), (109, true, 15), (110, true, 25), (111, true, 12), (112, true, 22), (113, true, 3), (114, true, 3), (117, true, 10), (119, true, 10), (121, true, 10), (122, true, 10), (123, true, 10), (126, true, 20), (127, true, 10), (128, true, 10), (129, true, 10), (130, true, 10), (131, true, 10), (133, true, 10), (134, true, 10), (136, false, 180), (137, false, 160), (139, false, 40), (140, false, 130), (141, false, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
