import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse7)
    (cert := [(0, true, 122), (2, true, 60), (6, true, 122), (7, true, 122), (8, true, 122), (9, true, 142), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 18), (16, true, 2), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 4), (21, true, 16), (22, true, 122), (23, true, 20), (24, true, 122), (25, true, 82), (26, true, 20), (27, true, 20), (28, true, 122), (29, true, 122), (30, true, 20), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 18), (41, true, 2), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 18), (46, true, 2), (47, true, 20), (48, true, 20), (49, true, 14), (50, true, 6), (51, true, 20), (52, true, 142), (54, true, 20), (55, true, 976), (56, true, 610), (57, true, 142), (58, true, 122), (59, true, 20), (60, true, 122), (61, true, 752), (62, true, 610), (63, true, 142), (64, true, 20), (65, true, 142), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (71, true, 20), (73, true, 122), (74, true, 20), (75, true, 854), (79, true, 244), (81, true, 20), (83, true, 244), (84, true, 20), (87, true, 244), (89, true, 244), (90, true, 244), (91, true, 20), (92, true, 20), (93, true, 20), (94, true, 20), (95, true, 20), (96, true, 20), (97, true, 20), (98, true, 142), (100, true, 20), (101, true, 20), (102, true, 20), (103, true, 20), (104, true, 20), (105, true, 102), (106, true, 40), (107, true, 20), (108, true, 20), (109, true, 142), (111, true, 20), (112, true, 22), (113, true, 120), (115, true, 20), (116, true, 102), (117, true, 61), (119, true, 122), (120, true, 122), (121, true, 122), (122, true, 142), (123, true, 142), (124, true, 142), (125, true, 142), (126, true, 142), (127, true, 142), (128, true, 122), (129, true, 20), (130, true, 630), (131, false, 732), (133, true, 976), (134, true, 488), (138, true, 142), (139, true, 142), (140, true, 142), (141, true, 20), (142, false, 874)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse7)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (22, true, 1), (24, true, 1), (28, true, 1), (53, true, 2), (56, true, 1), (57, true, 6), (58, true, 1), (61, true, 2), (65, true, 2), (68, true, 2), (72, true, 2), (76, true, 2), (77, true, 2), (78, true, 1), (79, true, 2), (80, true, 4), (82, true, 1), (83, true, 2), (85, true, 1), (86, true, 1), (88, true, 1), (89, true, 2), (90, true, 2), (99, true, 2), (106, true, 2), (110, true, 2), (113, true, 2), (114, true, 2), (118, true, 1), (119, true, 2), (120, true, 2), (121, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (130, true, 1), (139, true, 6), (140, true, 2), (141, true, 2), (142, true, 4), (143, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse7_subset r hr


end ProofLab.Erdos1011N41
