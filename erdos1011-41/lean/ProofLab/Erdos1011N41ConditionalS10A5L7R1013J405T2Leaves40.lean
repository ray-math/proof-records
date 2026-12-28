import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse40
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse40)
    (cert := [(0, true, 400), (3, true, 310), (4, true, 90), (5, true, 41), (6, true, 310), (7, true, 269), (8, true, 155), (9, true, 155), (10, true, 90), (11, true, 408), (12, true, 57), (14, true, 155), (15, true, 155), (16, true, 220), (17, true, 245), (18, true, 90), (19, true, 90), (20, true, 80), (21, true, 10), (24, true, 90), (25, true, 90), (26, true, 90), (28, true, 90), (29, true, 90), (32, true, 310), (33, true, 310), (34, true, 310), (35, true, 90), (39, true, 90), (41, true, 90), (42, true, 40), (43, true, 40), (44, true, 10), (45, true, 310), (46, true, 310), (47, true, 155), (48, true, 10), (49, true, 155), (50, true, 253), (51, true, 212), (53, true, 90), (54, true, 40), (55, true, 50), (56, true, 90), (58, true, 50), (59, true, 40), (60, true, 8), (61, true, 106), (62, true, 163), (63, true, 49), (64, true, 25), (65, true, 90), (67, true, 310), (68, true, 310), (69, true, 90), (70, true, 90), (72, true, 90), (73, true, 90), (76, true, 90), (77, true, 90), (78, true, 90), (82, true, 90), (83, true, 90), (85, true, 90), (86, true, 90), (89, true, 90), (91, true, 90), (92, true, 90), (95, true, 20), (96, true, 70), (98, true, 90), (99, true, 30), (100, true, 60), (104, true, 90), (105, true, 90), (107, true, 90), (109, true, 30), (110, true, 20), (112, true, 40), (113, true, 155), (114, true, 400), (115, true, 400), (116, true, 400), (117, true, 400), (118, true, 90), (119, true, 400), (120, true, 400), (121, true, 400), (122, true, 310), (123, true, 90), (125, true, 310), (126, true, 310), (127, false, 10), (129, true, 115), (130, true, 620), (132, true, 310)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse40_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse40)
    (cert := [(0, true, 82), (1, true, 62), (2, true, 51), (4, true, 82), (6, true, 62), (8, true, 31), (9, true, 31), (10, true, 20), (11, true, 31), (12, true, 31), (13, true, 31), (14, true, 31), (15, true, 31), (16, true, 42), (17, true, 51), (18, true, 20), (19, true, 20), (22, true, 20), (23, true, 20), (25, true, 20), (26, true, 20), (27, true, 20), (29, true, 2), (30, true, 10), (31, true, 8), (32, true, 62), (33, true, 62), (34, true, 62), (36, true, 2), (37, true, 18), (38, true, 4), (39, true, 16), (40, true, 20), (42, true, 20), (45, true, 62), (46, true, 62), (47, true, 31), (48, true, 16), (49, true, 31), (50, true, 51), (51, true, 42), (52, true, 62), (53, true, 20), (54, true, 20), (57, true, 20), (58, true, 20), (63, true, 62), (64, true, 9), (65, true, 29), (66, true, 9), (67, true, 53), (69, true, 20), (71, true, 20), (72, true, 20), (74, true, 20), (75, true, 2), (76, true, 18), (77, true, 20), (79, true, 20), (80, true, 2), (81, true, 18), (83, true, 20), (84, true, 20), (87, true, 20), (88, true, 20), (90, true, 20), (93, true, 20), (94, true, 2), (95, true, 18), (97, true, 20), (101, true, 20), (102, true, 2), (103, true, 16), (104, true, 2), (106, true, 20), (108, true, 20), (110, true, 18), (111, true, 2), (113, true, 31), (114, true, 20), (115, true, 82), (116, true, 82), (117, true, 82), (118, true, 20), (119, true, 82), (120, true, 82), (121, true, 82), (122, true, 62), (123, true, 20), (125, true, 62), (126, true, 62), (127, false, 16), (129, true, 38), (130, true, 124), (131, true, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse40_subset r hr

end ProofLab.Erdos1011N41
