import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse49

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse49)
    (cert := [(0, true, 24), (1, true, 22), (2, true, 10), (3, true, 2), (4, true, 44), (5, true, 22), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 11), (14, true, 11), (15, true, 2), (16, true, 11), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 22), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 44), (40, true, 44), (41, true, 44), (42, true, 44), (43, true, 44), (44, true, 44), (45, true, 44), (46, true, 22), (47, true, 11), (48, true, 44), (49, true, 11), (50, true, 2), (51, true, 11), (52, true, 24), (53, true, 21), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 22), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 13), (77, true, 13), (78, true, 7), (79, true, 11), (80, true, 11), (81, true, 11), (82, true, 2), (83, true, 22), (84, true, 19), (85, true, 14), (86, true, 16), (87, true, 6), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 22), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 22), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 22), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 22), (110, true, 22), (111, true, 2), (112, true, 11), (113, true, 24), (114, true, 24), (115, true, 24), (116, true, 46), (117, true, 36), (118, true, 44), (119, true, 46), (120, true, 46), (121, true, 46), (122, true, 22), (123, true, 2), (125, true, 45), (126, true, 308), (127, true, 22), (128, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse49_subset r hr


end ProofLab.Erdos1011N41
