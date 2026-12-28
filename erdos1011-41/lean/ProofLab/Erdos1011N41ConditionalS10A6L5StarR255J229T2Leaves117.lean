import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse117
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf234 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse117)
    (cert := [(2, true, 5), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 5), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 10), (22, true, 10), (24, true, 10), (26, true, 10), (28, true, 10), (29, true, 20), (31, true, 5), (33, true, 20), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (39, true, 10), (40, true, 10), (43, true, 115), (44, true, 10), (47, true, 10), (48, true, 10), (50, true, 10), (52, true, 20), (53, true, 5), (56, true, 5), (57, true, 6), (58, true, 6), (59, true, 3), (60, true, 6), (61, true, 6), (62, true, 3), (63, true, 1), (64, true, 11), (65, true, 5), (66, true, 5), (67, true, 5), (68, true, 10), (69, true, 10), (71, true, 10), (73, true, 10), (76, true, 10), (77, true, 20), (79, true, 5), (82, true, 5), (83, true, 10), (85, true, 10), (88, true, 10), (89, true, 20), (92, true, 5), (94, true, 5), (95, true, 10), (98, true, 10), (99, true, 20), (102, true, 5), (104, true, 5), (106, true, 10), (107, true, 20), (109, true, 5), (111, true, 20), (112, true, 5), (114, true, 5), (115, true, 5), (116, true, 10), (117, true, 5), (120, true, 10), (121, true, 10), (122, true, 10), (123, true, 10), (124, true, 10), (125, true, 10), (128, true, 15), (130, false, 10), (132, false, 20), (133, false, 115), (134, false, 5), (136, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse117_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf235 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse117)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (21, true, 10), (23, true, 10), (25, true, 10), (27, true, 10), (28, true, 10), (30, true, 20), (32, true, 5), (33, true, 30), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 10), (39, true, 100), (41, true, 5), (42, true, 5), (45, true, 10), (46, true, 10), (48, true, 10), (49, true, 10), (51, true, 20), (54, true, 5), (55, true, 5), (57, true, 6), (58, true, 6), (59, true, 3), (60, true, 6), (61, true, 6), (62, true, 3), (63, true, 1), (64, true, 11), (65, true, 5), (66, true, 5), (67, true, 5), (68, true, 10), (70, true, 10), (72, true, 10), (74, true, 10), (75, true, 10), (78, true, 20), (80, true, 5), (81, true, 5), (84, true, 10), (86, true, 10), (87, true, 10), (90, true, 20), (91, true, 5), (93, true, 5), (96, true, 10), (97, true, 10), (100, true, 20), (101, true, 5), (103, true, 5), (105, true, 10), (108, true, 20), (109, true, 5), (110, true, 20), (112, true, 5), (113, true, 5), (115, true, 5), (118, true, 5), (119, true, 10), (120, true, 10), (122, true, 10), (123, true, 10), (124, true, 10), (125, true, 10), (128, true, 20), (130, false, 100), (132, false, 30), (134, false, 5), (136, true, 10), (138, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse117_subset r hr

end ProofLab.Erdos1011N41
