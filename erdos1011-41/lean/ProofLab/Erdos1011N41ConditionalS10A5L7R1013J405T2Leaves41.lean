import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse41
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse41)
    (cert := [(0, true, 13), (1, true, 6), (2, true, 9), (3, true, 13), (4, true, 9), (5, true, 10), (6, true, 3), (7, true, 5), (8, true, 5), (9, true, 1), (10, true, 1), (11, true, 7), (12, true, 7), (13, true, 5), (14, true, 5), (15, true, 3), (16, true, 6), (17, true, 6), (18, true, 2), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 10), (35, true, 1), (36, true, 1), (37, true, 10), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 10), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 1), (48, true, 10), (49, true, 5), (50, true, 10), (51, true, 5), (52, true, 8), (53, true, 7), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 9), (60, true, 1), (61, true, 1), (62, true, 10), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 1), (79, true, 1), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 1), (96, true, 1), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 1), (110, true, 1), (111, true, 5), (112, true, 7), (113, true, 13), (114, true, 3), (115, true, 13), (116, true, 13), (117, true, 13), (118, true, 13), (119, true, 13), (120, true, 10), (121, true, 2), (122, true, 1), (123, true, 10), (124, true, 10), (125, true, 10), (126, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse41_subset r hr

end ProofLab.Erdos1011N41
