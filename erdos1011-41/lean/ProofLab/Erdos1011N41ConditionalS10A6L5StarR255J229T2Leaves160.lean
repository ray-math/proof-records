import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse160
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf320 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse160)
    (cert := [(3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (21, true, 10), (23, true, 10), (25, true, 10), (27, true, 10), (28, true, 20), (31, true, 5), (33, true, 5), (34, true, 90), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 10), (39, true, 20), (40, true, 10), (41, true, 30), (42, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (49, true, 20), (51, true, 5), (53, true, 5), (54, true, 6), (55, true, 6), (56, true, 3), (57, true, 6), (58, true, 6), (59, true, 3), (60, true, 1), (61, true, 11), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 10), (66, true, 10), (68, true, 10), (70, true, 10), (73, true, 10), (74, true, 20), (76, true, 5), (79, true, 5), (80, true, 10), (82, true, 10), (85, true, 10), (86, true, 20), (89, true, 5), (91, true, 5), (92, true, 10), (95, true, 10), (96, true, 20), (98, true, 5), (101, true, 5), (103, true, 10), (104, true, 20), (106, true, 5), (109, true, 20), (110, true, 5), (111, true, 5), (112, true, 5), (113, true, 10), (114, true, 10), (115, true, 10), (116, true, 5), (118, true, 10), (119, true, 10), (120, true, 10), (121, true, 10), (123, true, 20), (125, false, 20), (129, false, 30), (130, false, 5), (131, false, 90), (133, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse160_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf321 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse160)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 10), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (20, true, 10), (22, true, 10), (24, true, 10), (26, true, 10), (27, true, 10), (29, true, 20), (30, true, 5), (32, true, 10), (33, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 10), (39, true, 120), (40, true, 10), (43, true, 10), (44, true, 10), (46, true, 10), (48, true, 10), (50, true, 20), (52, true, 5), (53, true, 5), (54, true, 6), (55, true, 6), (56, true, 3), (57, true, 6), (58, true, 6), (59, true, 3), (60, true, 1), (61, true, 11), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 10), (67, true, 10), (69, true, 10), (71, true, 10), (72, true, 10), (75, true, 20), (77, true, 5), (78, true, 5), (81, true, 10), (83, true, 10), (84, true, 10), (87, true, 20), (88, true, 5), (90, true, 5), (93, true, 10), (94, true, 10), (97, true, 20), (99, true, 5), (100, true, 5), (102, true, 10), (105, true, 20), (107, true, 5), (108, true, 20), (110, true, 5), (111, true, 5), (112, true, 5), (115, true, 5), (116, true, 10), (117, true, 10), (118, true, 10), (119, true, 10), (120, true, 10), (121, true, 10), (123, true, 20), (125, false, 120), (128, false, 10), (130, false, 5), (133, true, 10), (134, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse160_subset r hr

end ProofLab.Erdos1011N41
