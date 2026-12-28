import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse126
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf252 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse126)
    (cert := [(1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (20, true, 20), (22, true, 35), (23, true, 35), (25, true, 35), (28, true, 20), (31, true, 20), (33, true, 10), (34, true, 10), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 70), (49, true, 190), (50, true, 35), (51, true, 70), (53, true, 35), (54, true, 35), (60, true, 70), (64, true, 70), (67, true, 20), (69, true, 630), (74, true, 20), (77, true, 20), (79, true, 20), (80, true, 20), (81, true, 90), (84, true, 42), (85, true, 42), (86, true, 21), (88, true, 42), (89, true, 42), (90, true, 21), (92, true, 7), (93, true, 77), (95, true, 35), (96, true, 35), (97, true, 35), (98, true, 70), (102, true, 20), (106, true, 20), (108, true, 20), (109, true, 20), (110, true, 90), (113, true, 20), (115, true, 20), (116, true, 20), (117, true, 90), (121, true, 20), (122, true, 20), (123, true, 90), (125, true, 20), (127, true, 90), (128, true, 90), (129, true, 20), (130, true, 15), (132, true, 70), (133, true, 70), (134, true, 70), (135, true, 70), (136, true, 50), (137, true, 70), (138, true, 70), (142, true, 70), (145, false, 630), (146, false, 190), (148, true, 70), (149, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse126_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf253 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse126)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (5, true, 20), (6, true, 14), (7, true, 20), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 4), (19, true, 2), (21, true, 6), (22, true, 7), (23, true, 7), (24, true, 6), (25, true, 7), (26, true, 6), (27, true, 6), (29, true, 6), (30, true, 6), (32, true, 6), (35, true, 2), (36, true, 4), (39, true, 14), (41, true, 6), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 158), (50, true, 7), (52, true, 6), (53, true, 26), (54, true, 7), (55, true, 12), (56, true, 6), (57, true, 6), (58, true, 34), (59, true, 6), (60, true, 48), (61, true, 14), (62, true, 6), (63, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 148), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (81, true, 20), (82, true, 6), (83, true, 6), (84, true, 2), (85, true, 13), (86, true, 6), (87, true, 6), (88, true, 7), (89, true, 14), (91, true, 6), (94, true, 14), (95, true, 13), (97, true, 8), (98, true, 2), (99, true, 5), (100, true, 7), (101, true, 6), (103, true, 6), (104, true, 6), (105, true, 6), (106, true, 6), (107, true, 6), (108, true, 6), (110, true, 20), (111, true, 6), (112, true, 6), (113, true, 6), (114, true, 6), (115, true, 6), (118, true, 8), (119, true, 12), (120, true, 6), (121, true, 6), (123, true, 20), (124, true, 6), (126, true, 20), (128, true, 14), (130, true, 7), (131, true, 14), (132, true, 20), (133, true, 6), (134, true, 20), (135, true, 20), (136, true, 20), (137, true, 20), (138, true, 14), (139, true, 6), (140, true, 12), (141, false, 34), (142, true, 48), (143, true, 19), (144, true, 14), (145, false, 148), (146, false, 158), (147, true, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse126_subset r hr

end ProofLab.Erdos1011N41
