import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse28)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 7), (15, true, 9), (16, true, 3), (18, true, 1), (19, true, 5), (20, true, 5), (21, true, 5), (23, true, 1), (24, true, 1), (25, true, 1), (27, true, 1), (28, true, 1), (30, true, 6), (31, true, 5), (32, true, 10), (33, true, 5), (34, true, 55), (36, true, 5), (37, true, 5), (39, true, 10), (40, true, 1), (42, true, 1), (44, true, 1), (47, true, 1), (48, true, 1), (50, true, 11), (52, true, 6), (53, true, 6), (54, true, 3), (55, true, 6), (56, true, 6), (57, true, 3), (58, true, 1), (59, true, 11), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 10), (65, true, 1), (67, true, 1), (69, true, 1), (71, true, 1), (73, true, 11), (75, true, 1), (78, true, 1), (79, true, 1), (81, true, 11), (83, true, 1), (85, true, 1), (88, true, 11), (91, true, 1), (92, true, 9), (93, true, 2), (95, true, 11), (97, true, 1), (98, true, 4), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, true, 10), (105, true, 9), (110, true, 10), (111, false, 55), (112, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse28_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse28)
    (cert := [(2, true, 60), (3, true, 60), (4, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 50), (12, true, 10), (13, true, 60), (14, true, 60), (17, true, 5), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (28, true, 5), (29, true, 20), (30, true, 45), (32, true, 60), (33, true, 30), (35, true, 60), (36, true, 30), (37, true, 30), (38, true, 435), (41, true, 5), (43, true, 5), (45, true, 5), (46, true, 5), (49, true, 5), (51, true, 65), (52, true, 36), (53, true, 36), (54, true, 18), (55, true, 30), (56, true, 30), (57, true, 30), (59, true, 60), (60, true, 36), (61, true, 36), (62, true, 18), (63, true, 6), (64, true, 66), (66, true, 5), (68, true, 5), (70, true, 5), (72, true, 5), (74, true, 65), (76, true, 5), (77, true, 5), (80, true, 5), (82, true, 65), (84, true, 5), (86, true, 5), (87, true, 30), (89, true, 35), (90, true, 5), (94, true, 65), (96, true, 65), (97, true, 5), (98, true, 25), (99, true, 60), (101, true, 60), (102, true, 60), (103, true, 55), (104, true, 60), (105, true, 60), (106, true, 60), (110, true, 60), (111, true, 60), (116, false, 435)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse28_subset r hr


end ProofLab.Erdos1011N41
