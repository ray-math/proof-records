import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse18)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (6, true, 5), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (18, true, 10), (19, true, 5), (20, true, 5), (21, true, 5), (23, true, 10), (25, true, 10), (27, true, 10), (29, true, 10), (30, true, 10), (33, true, 20), (34, true, 5), (35, true, 90), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (46, true, 20), (47, true, 5), (48, true, 5), (49, true, 6), (50, true, 6), (51, true, 3), (52, true, 6), (53, true, 6), (54, true, 3), (55, true, 1), (56, true, 11), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 10), (62, true, 10), (64, true, 10), (66, true, 10), (68, true, 10), (70, true, 20), (71, true, 5), (72, true, 5), (74, true, 10), (76, true, 10), (78, true, 10), (80, true, 20), (81, true, 5), (82, true, 5), (84, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 5), (90, true, 5), (91, true, 10), (94, true, 20), (95, true, 5), (97, true, 20), (100, true, 5), (101, true, 5), (102, true, 5), (105, true, 10), (107, true, 10), (108, true, 5), (109, true, 10), (110, true, 10), (111, true, 10), (113, true, 10), (116, false, 5), (117, false, 90), (118, false, 15), (119, true, 10), (121, false, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse18)
    (cert := [(0, true, 20), (2, true, 20), (4, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (15, true, 20), (16, true, 5), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (24, true, 10), (26, true, 10), (28, true, 10), (31, true, 10), (32, true, 30), (35, true, 50), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 5), (45, true, 5), (46, true, 30), (49, true, 12), (50, true, 12), (51, true, 6), (52, true, 12), (53, true, 12), (54, true, 6), (55, true, 2), (56, true, 22), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 20), (61, true, 10), (63, true, 10), (65, true, 10), (67, true, 10), (69, true, 30), (73, true, 10), (75, true, 10), (77, true, 10), (79, true, 30), (83, true, 10), (85, true, 10), (87, true, 30), (92, true, 10), (93, true, 30), (96, true, 20), (98, true, 5), (99, true, 5), (103, true, 10), (104, true, 10), (106, true, 20), (108, true, 20), (110, true, 20), (111, true, 20), (112, true, 20), (117, false, 50), (121, true, 20), (122, false, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse18_subset r hr


end ProofLab.Erdos1011N41
