import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse44
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf88 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse44)
    (cert := [(0, true, 10), (2, true, 5), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 5), (18, true, 5), (19, true, 5), (21, true, 5), (50, true, 5), (55, true, 10), (57, true, 5), (58, true, 6), (59, true, 3), (60, true, 6), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 10), (69, true, 10), (71, true, 10), (73, true, 70), (76, true, 10), (78, true, 10), (80, true, 10), (81, true, 5), (82, true, 5), (83, true, 10), (85, true, 20), (86, true, 5), (87, true, 5), (88, true, 5), (90, true, 5), (91, true, 6), (92, true, 3), (93, true, 6), (95, true, 1), (96, true, 11), (100, true, 10), (109, true, 5), (116, true, 5), (120, true, 5), (124, true, 5), (125, true, 5), (126, true, 5), (129, true, 5), (130, true, 10), (131, true, 5), (132, true, 10), (134, true, 10), (135, true, 10), (136, true, 10), (137, true, 10), (138, true, 10), (139, true, 5), (141, true, 10), (142, true, 10), (145, false, 5), (146, true, 10), (148, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse44_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse44)
    (cert := [(0, true, 370), (1, true, 290), (2, true, 290), (4, true, 290), (6, true, 290), (7, true, 290), (10, true, 290), (11, true, 290), (12, true, 80), (13, true, 80), (14, true, 80), (15, true, 80), (16, true, 80), (17, true, 80), (20, true, 80), (21, true, 290), (22, true, 142), (23, true, 148), (24, true, 290), (25, true, 80), (26, true, 80), (27, true, 80), (28, true, 80), (29, true, 80), (30, true, 20), (31, true, 60), (32, true, 80), (33, true, 80), (34, true, 50), (35, true, 30), (36, true, 80), (37, true, 80), (38, true, 80), (39, true, 80), (40, true, 20), (41, true, 60), (42, true, 50), (43, true, 30), (44, true, 50), (45, true, 30), (46, true, 70), (47, true, 10), (48, true, 80), (49, true, 80), (51, true, 80), (52, true, 80), (53, true, 20), (54, true, 60), (55, true, 80), (56, true, 370), (57, true, 290), (58, true, 296), (59, true, 68), (60, true, 216), (61, true, 3560), (65, true, 660), (66, true, 370), (67, true, 290), (68, true, 80), (69, true, 370), (70, true, 80), (72, true, 80), (74, true, 370), (75, true, 80), (77, true, 80), (79, true, 80), (84, true, 290), (89, true, 80), (90, true, 290), (92, true, 580), (94, true, 290), (95, true, 358), (96, true, 438), (97, true, 142), (98, true, 358), (99, true, 370), (101, true, 660), (102, true, 80), (103, true, 80), (104, true, 80), (105, true, 80), (106, true, 80), (107, true, 80), (108, true, 80), (110, true, 80), (111, true, 80), (112, true, 80), (113, true, 80), (114, true, 80), (115, true, 80), (117, true, 80), (118, true, 80), (119, true, 80), (121, true, 80), (122, true, 80), (123, true, 80), (127, true, 80), (128, true, 145), (130, true, 370), (131, true, 370), (132, true, 370), (133, true, 370), (134, true, 370), (135, true, 370), (136, true, 370), (137, true, 370), (138, true, 370), (140, true, 80), (141, true, 370), (142, true, 370), (144, true, 290), (146, true, 80), (147, true, 370), (148, true, 370), (149, false, 3850)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse44_subset r hr

end ProofLab.Erdos1011N41
