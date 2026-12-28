import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse68
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse68)
    (cert := [(0, true, 46), (1, true, 19), (2, true, 15), (3, true, 7), (6, true, 46), (7, true, 34), (8, true, 29), (9, true, 34), (12, true, 17), (13, true, 17), (14, true, 17), (17, true, 12), (18, true, 12), (19, true, 10), (20, true, 2), (21, true, 12), (22, true, 10), (23, true, 2), (24, true, 12), (25, true, 12), (26, true, 4), (27, true, 8), (28, true, 12), (32, true, 34), (40, true, 34), (41, true, 34), (42, true, 34), (43, true, 34), (44, true, 12), (45, true, 6), (46, true, 6), (47, true, 12), (48, true, 12), (49, true, 68), (50, true, 17), (51, true, 84), (52, true, 22), (53, true, 29), (55, true, 72), (56, true, 17), (58, true, 22), (59, true, 29), (62, true, 27), (64, true, 7), (66, true, 17), (67, true, 12), (68, true, 17), (69, true, 17), (70, true, 17), (71, true, 34), (73, true, 12), (74, true, 12), (75, true, 12), (76, true, 62), (78, true, 34), (79, true, 12), (80, true, 12), (81, true, 12), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 12), (86, true, 12), (87, true, 34), (89, true, 12), (90, true, 12), (91, true, 12), (92, true, 2), (93, true, 10), (94, true, 12), (95, true, 12), (96, true, 12), (97, true, 12), (98, true, 34), (100, true, 34), (104, true, 34), (107, true, 34), (108, true, 12), (109, true, 12), (110, true, 12), (111, true, 12), (112, true, 12), (113, true, 17), (114, true, 46), (115, true, 46), (116, true, 12), (117, true, 46), (118, true, 46), (119, true, 46), (120, true, 46), (121, true, 46), (122, true, 19), (123, true, 12), (125, false, 68), (126, false, 84), (127, false, 72), (128, false, 62), (131, true, 136)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse68_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse68)
    (cert := [(2, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 80), (12, true, 45), (13, true, 45), (14, true, 45), (15, true, 35), (16, true, 35), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (49, true, 50), (50, true, 45), (51, true, 260), (52, true, 63), (54, true, 72), (55, true, 170), (56, true, 45), (57, true, 54), (58, true, 27), (59, true, 54), (60, true, 89), (61, true, 26), (62, true, 99), (63, true, 54), (65, true, 225), (70, true, 135), (72, true, 90), (77, true, 10), (78, true, 90), (88, true, 90), (99, true, 90), (100, true, 10), (101, true, 60), (102, true, 10), (103, true, 10), (105, true, 90), (106, true, 90), (113, true, 45), (124, true, 20), (125, false, 50), (126, false, 260), (127, false, 170), (128, true, 10), (129, false, 270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse68_subset r hr

end ProofLab.Erdos1011N41
