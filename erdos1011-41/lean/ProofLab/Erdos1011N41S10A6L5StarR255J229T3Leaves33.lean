import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse33)
    (cert := [(0, true, 13), (1, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 9), (13, true, 11), (14, true, 11), (16, true, 11), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (22, true, 9), (23, true, 14), (24, true, 4), (26, true, 13), (27, true, 99), (28, true, 22), (29, true, 22), (30, true, 11), (33, true, 11), (35, true, 22), (36, true, 267), (38, true, 9), (39, true, 22), (40, true, 11), (41, true, 13), (42, true, 9), (43, true, 9), (44, true, 9), (45, true, 9), (47, true, 31), (48, true, 77), (50, true, 33), (51, true, 11), (53, true, 22), (56, true, 11), (59, true, 11), (61, true, 33), (62, true, 11), (63, true, 11), (64, true, 9), (65, true, 9), (66, true, 9), (67, true, 9), (69, true, 31), (70, true, 9), (71, true, 9), (72, true, 9), (73, true, 31), (75, true, 9), (76, true, 9), (78, true, 31), (79, true, 9), (80, true, 31), (83, true, 31), (85, true, 9), (86, true, 2), (87, true, 22), (88, true, 22), (89, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (97, true, 99), (98, true, 22), (100, true, 22), (103, true, 46), (104, true, 11), (106, false, 77), (107, false, 267)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse33_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse33)
    (cert := [(2, true, 30), (3, true, 30), (4, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (13, true, 20), (14, true, 20), (15, true, 10), (16, true, 20), (17, true, 10), (25, true, 30), (27, true, 60), (28, true, 20), (30, true, 20), (31, true, 10), (32, true, 70), (34, true, 10), (35, true, 30), (37, true, 30), (39, true, 30), (41, true, 30), (46, true, 30), (48, true, 30), (49, true, 16), (50, true, 34), (51, true, 6), (52, true, 12), (53, true, 32), (54, true, 6), (55, true, 26), (57, true, 16), (58, true, 4), (60, true, 50), (63, true, 40), (68, true, 30), (74, true, 30), (77, true, 30), (81, true, 30), (82, true, 30), (84, true, 5), (86, true, 10), (87, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 30), (94, true, 30), (95, true, 30), (97, true, 60), (100, true, 30), (103, true, 60), (106, false, 30), (107, true, 30), (108, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse33_subset r hr


end ProofLab.Erdos1011N41
