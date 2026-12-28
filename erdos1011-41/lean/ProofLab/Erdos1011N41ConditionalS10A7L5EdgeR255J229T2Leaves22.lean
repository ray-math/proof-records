import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse22
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse22)
    (cert := [(0, true, 160), (1, true, 176), (2, true, 160), (3, true, 166), (4, true, 160), (5, true, 176), (6, true, 176), (7, true, 176), (8, true, 176), (9, true, 176), (10, true, 176), (11, true, 346), (12, true, 176), (13, true, 334), (14, true, 176), (15, true, 10), (17, true, 16), (18, true, 10), (20, true, 16), (21, true, 10), (23, true, 16), (24, true, 10), (26, true, 16), (27, true, 10), (29, true, 16), (30, true, 10), (32, true, 16), (33, true, 10), (35, true, 16), (36, true, 100), (37, true, 100), (38, true, 10), (39, true, 50), (40, true, 100), (41, true, 66), (42, true, 10), (44, true, 16), (45, true, 10), (47, true, 16), (48, true, 10), (50, true, 16), (51, true, 10), (53, true, 16), (54, true, 10), (56, true, 16), (57, true, 10), (59, true, 16), (60, true, 10), (62, true, 16), (63, true, 100), (64, true, 166), (65, true, 150), (66, true, 100), (67, true, 10), (68, true, 50), (69, true, 100), (70, true, 292), (71, true, 150), (72, true, 20), (73, true, 10), (74, true, 160), (77, true, 16), (78, true, 170), (79, true, 10), (81, true, 16), (82, true, 10), (84, true, 16), (85, true, 158), (87, true, 150), (88, true, 10), (90, true, 16), (91, true, 10), (93, true, 16), (94, true, 10), (96, true, 16), (97, true, 10), (99, true, 6), (100, true, 10), (101, true, 16), (103, true, 250), (104, true, 150), (105, true, 50), (106, true, 200), (107, true, 10), (108, true, 200), (109, true, 60), (110, true, 352), (111, true, 216), (112, true, 10), (114, true, 16), (115, true, 10), (117, true, 16), (118, true, 10), (120, true, 16), (121, true, 10), (123, true, 16), (124, true, 10), (126, true, 16), (127, true, 10), (129, true, 12), (130, true, 4), (131, true, 150), (132, true, 10), (134, true, 16), (135, true, 25), (136, true, 50), (137, true, 166), (138, true, 166), (139, true, 166), (140, true, 150), (141, true, 150), (142, true, 150), (143, true, 150), (144, true, 10), (145, true, 16), (146, false, 358), (148, true, 170), (150, true, 316), (151, true, 16), (152, true, 160), (153, true, 150), (154, false, 170), (155, false, 158), (156, true, 162), (157, true, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse22)
    (cert := [(1, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (19, true, 1), (22, true, 1), (25, true, 1), (28, true, 1), (31, true, 1), (34, true, 1), (41, true, 1), (43, true, 1), (46, true, 1), (49, true, 1), (52, true, 1), (55, true, 1), (58, true, 1), (61, true, 1), (70, true, 30), (75, true, 30), (76, true, 1), (80, true, 1), (83, true, 1), (86, true, 30), (89, true, 1), (92, true, 1), (95, true, 1), (98, true, 1), (101, true, 1), (102, true, 1), (111, true, 1), (113, true, 1), (116, true, 1), (119, true, 1), (122, true, 1), (125, true, 1), (128, true, 1), (133, true, 1), (137, true, 1), (138, true, 1), (139, true, 1), (145, true, 1), (146, false, 31), (151, true, 2), (152, true, 30), (155, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse22_subset r hr

end ProofLab.Erdos1011N41
