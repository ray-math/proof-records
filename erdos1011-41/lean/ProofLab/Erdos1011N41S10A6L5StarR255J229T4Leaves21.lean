import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse21)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (5, true, 5), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (19, true, 10), (21, true, 10), (22, true, 5), (23, true, 5), (25, true, 10), (27, true, 10), (29, true, 20), (31, true, 5), (32, true, 95), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 10), (38, true, 10), (40, true, 10), (41, true, 10), (43, true, 10), (45, true, 20), (47, true, 5), (49, true, 5), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 6), (55, true, 6), (56, true, 3), (57, true, 1), (58, true, 11), (59, true, 5), (60, true, 5), (61, true, 5), (63, true, 10), (64, true, 10), (67, true, 10), (69, true, 10), (70, true, 10), (73, true, 20), (75, true, 5), (76, true, 5), (78, true, 10), (80, true, 10), (81, true, 10), (83, true, 20), (86, true, 5), (88, true, 5), (90, true, 10), (92, true, 10), (93, true, 5), (94, true, 15), (95, true, 5), (96, true, 5), (98, true, 10), (102, true, 20), (104, true, 5), (105, true, 20), (107, true, 5), (109, true, 5), (111, true, 5), (113, true, 10), (114, true, 10), (115, true, 5), (116, true, 10), (117, true, 10), (118, true, 10), (120, true, 10), (123, false, 5), (124, false, 95), (125, true, 10), (126, false, 5), (127, false, 10), (128, false, 225)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse21)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 5), (6, true, 10), (7, true, 10), (8, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 10), (20, true, 10), (22, true, 10), (24, true, 10), (26, true, 10), (28, true, 20), (30, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (37, true, 10), (39, true, 10), (40, true, 10), (42, true, 10), (44, true, 10), (46, true, 20), (48, true, 5), (50, true, 5), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 5), (55, true, 5), (56, true, 5), (58, true, 10), (59, true, 6), (60, true, 6), (61, true, 3), (62, true, 1), (63, true, 11), (65, true, 10), (66, true, 10), (68, true, 10), (71, true, 10), (72, true, 20), (74, true, 5), (76, true, 5), (77, true, 10), (79, true, 10), (82, true, 10), (84, true, 20), (85, true, 5), (87, true, 5), (89, true, 10), (91, true, 10), (93, true, 20), (95, true, 5), (97, true, 5), (99, true, 5), (100, true, 5), (101, true, 20), (103, true, 5), (106, true, 20), (108, true, 5), (110, true, 5), (111, true, 5), (112, true, 10), (114, true, 5), (115, true, 10), (116, true, 10), (117, true, 10), (118, true, 10), (119, true, 10), (120, true, 10), (123, false, 5), (125, true, 10), (126, false, 5), (128, true, 10), (129, false, 150), (130, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse21_subset r hr


end ProofLab.Erdos1011N41
