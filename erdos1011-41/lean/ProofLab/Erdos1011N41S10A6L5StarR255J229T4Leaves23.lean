import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse23)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (5, true, 5), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (19, true, 10), (21, true, 10), (23, true, 10), (25, true, 10), (26, true, 10), (30, true, 20), (32, true, 5), (33, true, 90), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (44, true, 20), (45, true, 5), (47, true, 5), (49, true, 6), (50, true, 6), (51, true, 3), (52, true, 6), (53, true, 6), (54, true, 3), (55, true, 1), (56, true, 11), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 10), (62, true, 10), (64, true, 10), (66, true, 10), (68, true, 10), (71, true, 20), (74, true, 5), (75, true, 5), (77, true, 10), (79, true, 10), (81, true, 10), (84, true, 20), (85, true, 5), (88, true, 5), (90, true, 10), (91, true, 10), (93, true, 10), (94, true, 10), (95, true, 5), (96, true, 5), (97, true, 10), (101, true, 20), (102, true, 5), (105, true, 20), (107, true, 5), (109, true, 5), (110, true, 5), (113, true, 10), (115, true, 10), (116, true, 5), (117, true, 10), (118, true, 10), (119, true, 10), (121, true, 10), (124, false, 5), (125, false, 90), (126, true, 10), (127, false, 10), (128, true, 10), (129, false, 225)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse23)
    (cert := [(0, true, 70), (2, true, 70), (4, true, 70), (6, true, 45), (7, true, 70), (8, true, 15), (9, true, 70), (13, true, 60), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 60), (20, true, 60), (22, true, 60), (24, true, 60), (27, true, 50), (28, true, 10), (29, true, 130), (31, true, 25), (33, true, 300), (34, true, 35), (35, true, 35), (36, true, 35), (37, true, 60), (38, true, 60), (39, true, 60), (40, true, 60), (42, true, 30), (43, true, 30), (44, true, 130), (46, true, 25), (48, true, 25), (49, true, 42), (50, true, 42), (51, true, 21), (52, true, 42), (53, true, 42), (54, true, 21), (55, true, 7), (56, true, 77), (57, true, 35), (58, true, 35), (59, true, 35), (60, true, 70), (61, true, 60), (63, true, 60), (65, true, 60), (67, true, 20), (69, true, 40), (70, true, 130), (72, true, 20), (73, true, 5), (75, true, 25), (76, true, 60), (78, true, 60), (80, true, 50), (82, true, 10), (83, true, 130), (85, true, 25), (86, true, 5), (87, true, 20), (89, true, 60), (92, true, 60), (93, true, 130), (95, true, 25), (96, true, 25), (98, true, 40), (99, true, 20), (100, true, 130), (103, true, 25), (104, true, 70), (106, true, 60), (107, true, 25), (108, true, 25), (110, true, 25), (111, true, 10), (112, true, 10), (114, true, 70), (116, true, 70), (117, true, 25), (118, true, 70), (119, true, 70), (120, true, 70), (121, true, 70), (124, false, 25), (125, false, 300), (126, true, 55), (127, false, 75), (128, true, 70), (129, true, 70), (130, false, 1185)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse23_subset r hr


end ProofLab.Erdos1011N41
