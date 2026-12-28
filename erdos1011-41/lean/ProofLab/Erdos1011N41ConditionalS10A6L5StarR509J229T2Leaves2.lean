import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse2
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse2)
    (cert := [(0, true, 5), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 5), (5, true, 5), (6, true, 1), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 1), (11, true, 3), (12, true, 3), (19, true, 1), (20, true, 5), (23, true, 3), (49, true, 1), (50, true, 2), (56, true, 5), (57, true, 37), (60, true, 3), (61, true, 9), (62, true, 3), (63, true, 2), (64, true, 5), (65, true, 2), (68, true, 4), (70, true, 6), (72, true, 5), (74, true, 6), (76, true, 6), (78, true, 5), (79, true, 1), (80, true, 4), (81, true, 2), (82, true, 6), (84, true, 12), (85, true, 3), (86, true, 1), (87, true, 2), (89, true, 3), (90, true, 3), (91, true, 3), (94, true, 9), (95, true, 8), (97, true, 6), (101, true, 5), (102, true, 1), (109, true, 2), (110, true, 1), (117, true, 3), (121, true, 1), (122, true, 2), (126, true, 3), (127, true, 3), (128, true, 2), (129, true, 1), (132, true, 3), (134, true, 5), (135, true, 5), (136, true, 4), (137, true, 5), (138, true, 5), (139, true, 5), (141, true, 5), (142, true, 5), (143, true, 5), (146, true, 4), (147, false, 8), (148, true, 5), (149, true, 5), (150, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse2)
    (cert := [(0, true, 518), (3, true, 179), (4, true, 406), (5, true, 406), (7, true, 406), (8, true, 406), (9, true, 406), (11, true, 227), (12, true, 227), (13, true, 112), (14, true, 112), (15, true, 112), (16, true, 112), (17, true, 112), (18, true, 112), (21, true, 42), (22, true, 70), (23, true, 227), (24, true, 70), (25, true, 42), (26, true, 48), (27, true, 48), (28, true, 112), (29, true, 112), (30, true, 112), (31, true, 112), (32, true, 28), (33, true, 84), (34, true, 112), (35, true, 28), (36, true, 84), (37, true, 112), (38, true, 112), (39, true, 112), (40, true, 112), (41, true, 112), (42, true, 42), (43, true, 70), (44, true, 112), (45, true, 112), (46, true, 112), (47, true, 112), (48, true, 112), (51, true, 112), (52, true, 112), (53, true, 28), (54, true, 70), (55, true, 14), (56, true, 112), (58, true, 518), (59, true, 3929), (61, true, 745), (62, true, 227), (63, true, 291), (64, true, 163), (65, true, 179), (66, true, 518), (67, true, 112), (68, true, 518), (69, true, 112), (71, true, 112), (72, true, 518), (73, true, 112), (75, true, 112), (77, true, 112), (83, true, 406), (88, true, 112), (91, true, 227), (92, true, 243), (93, true, 243), (94, true, 147), (96, true, 112), (98, true, 566), (99, true, 16), (100, true, 32), (101, true, 454), (103, true, 112), (104, true, 112), (105, true, 112), (106, true, 112), (107, true, 112), (108, true, 112), (111, true, 112), (112, true, 112), (113, true, 112), (114, true, 112), (115, true, 112), (116, true, 112), (118, true, 112), (119, true, 112), (120, true, 112), (123, true, 112), (124, true, 112), (125, true, 112), (130, true, 112), (131, true, 24), (133, true, 179), (134, true, 518), (135, true, 518), (136, true, 518), (137, true, 518), (138, true, 518), (139, true, 518), (140, true, 518), (141, true, 518), (142, true, 518), (143, true, 406), (144, true, 112), (145, true, 518), (146, true, 518), (147, false, 160), (148, true, 518), (149, true, 112), (150, true, 518), (151, false, 4156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse2_subset r hr

end ProofLab.Erdos1011N41
