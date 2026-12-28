import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse37
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse37)
    (cert := [(0, true, 502), (1, true, 65), (2, true, 273), (3, true, 20), (4, true, 482), (5, true, 358), (6, true, 199), (7, true, 378), (8, true, 179), (9, true, 179), (10, true, 124), (11, true, 179), (12, true, 20), (13, true, 20), (14, true, 124), (15, true, 20), (16, true, 20), (17, true, 110), (18, true, 14), (19, true, 144), (20, true, 124), (21, true, 20), (22, true, 20), (23, true, 124), (24, true, 20), (25, true, 20), (26, true, 124), (27, true, 144), (28, true, 124), (29, true, 20), (30, true, 358), (32, true, 20), (33, true, 30), (34, true, 114), (37, true, 378), (38, true, 378), (39, true, 193), (40, true, 358), (41, true, 358), (42, true, 1794), (43, true, 179), (44, true, 542), (45, true, 50), (46, true, 323), (47, true, 164), (48, true, 1274), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 179), (53, true, 124), (54, true, 124), (55, true, 124), (56, true, 338), (57, true, 199), (58, true, 124), (59, true, 358), (60, true, 179), (61, true, 20), (62, true, 234), (63, true, 303), (64, true, 289), (65, true, 69), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 378), (74, true, 124), (75, true, 144), (76, true, 124), (77, true, 144), (78, true, 144), (79, true, 76), (80, true, 48), (81, true, 144), (82, true, 124), (83, true, 20), (84, true, 20), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (90, true, 20), (91, true, 378), (92, true, 14), (93, true, 110), (94, true, 144), (95, true, 124), (96, true, 144), (97, true, 144), (98, true, 48), (99, true, 76), (100, true, 144), (101, true, 124), (102, true, 20), (103, true, 20), (104, true, 20), (105, true, 20), (106, true, 378), (107, true, 378), (108, true, 378), (109, true, 378), (110, true, 124), (111, true, 144), (112, true, 124), (113, true, 144), (114, true, 62), (115, true, 62), (116, true, 20), (117, true, 179), (118, true, 417), (119, true, 482), (120, true, 482), (121, true, 482), (122, true, 124), (123, true, 502), (124, true, 502), (125, true, 502), (126, true, 358), (127, true, 124), (128, true, 20), (130, false, 20), (131, true, 756), (132, false, 1794), (133, false, 542), (134, false, 1274), (137, false, 20), (138, false, 124), (139, false, 124), (140, false, 124), (141, true, 909)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse37)
    (cert := [(31, true, 1), (35, true, 1), (36, true, 1), (125, true, 1), (129, false, 1), (140, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse37_subset r hr

end ProofLab.Erdos1011N41
