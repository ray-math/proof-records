import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse91
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf182 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse91)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 20), (5, true, 20), (6, true, 19), (8, true, 4), (9, true, 2), (10, true, 6), (11, true, 6), (12, true, 4), (13, true, 2), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 7), (18, true, 7), (19, true, 6), (20, true, 7), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 14), (28, true, 6), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 88), (36, true, 7), (37, true, 119), (38, true, 6), (39, true, 7), (40, true, 7), (41, true, 12), (43, true, 118), (45, true, 6), (46, true, 6), (48, true, 6), (50, true, 6), (51, true, 6), (52, true, 34), (53, true, 6), (54, true, 20), (55, true, 48), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 14), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 20), (71, true, 6), (72, true, 6), (73, true, 7), (74, true, 13), (75, true, 1), (76, true, 6), (77, true, 21), (78, true, 6), (79, true, 7), (80, true, 7), (81, true, 13), (82, true, 7), (83, true, 1), (84, true, 2), (85, true, 12), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (92, true, 6), (93, true, 20), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 6), (99, true, 20), (100, true, 6), (101, true, 6), (102, true, 20), (103, true, 6), (104, true, 20), (105, true, 14), (106, true, 7), (107, true, 20), (108, true, 20), (109, true, 20), (110, true, 20), (111, true, 20), (112, true, 20), (113, true, 14), (114, true, 6), (115, true, 12), (118, false, 34), (119, true, 68), (120, false, 88), (121, false, 119), (122, false, 118), (123, true, 14), (124, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse91_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf183 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse91)
    (cert := [(6, true, 1), (7, true, 1), (37, true, 1), (42, true, 1), (44, true, 2), (47, true, 1), (49, true, 1), (115, true, 1), (116, false, 1), (117, false, 1), (121, false, 1), (122, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse91_subset r hr

end ProofLab.Erdos1011N41
