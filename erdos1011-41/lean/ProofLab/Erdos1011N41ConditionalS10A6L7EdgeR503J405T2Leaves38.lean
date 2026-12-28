import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse38
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse38)
    (cert := [(0, true, 38), (4, true, 20), (6, true, 26), (9, true, 42), (11, true, 15), (13, true, 30), (14, true, 42), (15, true, 42), (16, true, 42), (17, true, 15), (18, true, 4), (19, true, 15), (20, true, 6), (21, true, 6), (22, true, 4), (23, true, 15), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 12), (28, true, 4), (29, true, 12), (30, true, 10), (31, true, 6), (32, true, 12), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 8), (37, true, 4), (38, true, 10), (39, true, 2), (40, true, 16), (41, true, 12), (42, true, 4), (43, true, 4), (44, true, 2), (45, true, 10), (46, true, 4), (47, true, 12), (48, true, 12), (49, true, 4), (50, true, 12), (51, true, 30), (52, true, 30), (53, true, 30), (54, true, 12), (55, true, 15), (56, true, 42), (57, true, 4), (58, true, 7), (59, true, 11), (60, true, 23), (61, true, 42), (62, true, 279), (64, true, 4), (66, true, 16), (67, true, 2), (68, true, 2), (69, true, 53), (70, true, 16), (72, true, 42), (73, true, 15), (74, true, 4), (75, true, 23), (76, true, 3), (77, true, 15), (78, true, 30), (79, true, 4), (80, true, 4), (81, true, 12), (82, true, 4), (83, true, 12), (84, true, 16), (85, true, 12), (86, true, 4), (87, true, 4), (88, true, 12), (89, true, 4), (90, true, 12), (91, true, 16), (92, true, 12), (93, true, 4), (94, true, 26), (96, true, 4), (97, true, 12), (98, true, 4), (99, true, 12), (100, true, 16), (101, true, 12), (102, true, 2), (103, true, 11), (104, true, 38), (105, true, 38), (106, true, 38), (107, true, 42), (108, true, 42), (109, true, 42), (110, true, 42), (111, true, 26), (112, true, 12), (113, true, 4), (115, true, 60), (118, true, 12), (119, true, 42), (120, true, 42), (121, true, 30), (123, false, 294)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse38_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse38)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 2), (3, true, 1), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 1), (19, true, 1), (23, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 9), (56, true, 2), (59, true, 3), (63, true, 9), (65, true, 10), (69, true, 3), (71, true, 2), (73, true, 1), (75, true, 1), (76, true, 2), (77, true, 1), (78, true, 2), (95, true, 2), (103, true, 1), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (110, true, 2), (111, true, 2), (115, true, 4), (117, true, 8), (118, true, 2), (119, true, 2), (121, true, 2), (122, true, 1), (123, true, 8), (124, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse38_subset r hr

end ProofLab.Erdos1011N41
