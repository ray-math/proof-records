import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse17)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 10), (6, true, 20), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 20), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 6), (16, true, 20), (17, true, 20), (20, true, 4), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 4), (27, true, 4), (29, true, 4), (31, true, 4), (32, true, 4), (33, true, 6), (34, true, 8), (35, true, 10), (36, true, 10), (37, true, 5), (38, true, 112), (39, true, 5), (40, true, 40), (41, true, 30), (42, true, 68), (45, true, 4), (47, true, 4), (48, true, 4), (50, true, 4), (52, true, 4), (54, true, 14), (56, true, 5), (57, true, 10), (60, true, 5), (61, true, 10), (63, true, 5), (64, true, 5), (65, true, 15), (69, true, 10), (70, true, 4), (71, true, 4), (73, true, 4), (75, true, 4), (77, true, 14), (79, true, 4), (81, true, 4), (82, true, 4), (83, true, 14), (85, true, 4), (86, true, 4), (88, true, 14), (90, true, 4), (92, true, 14), (94, true, 14), (96, true, 4), (97, true, 1), (98, true, 10), (99, true, 6), (100, true, 10), (101, true, 20), (102, true, 20), (103, true, 20), (104, true, 20), (105, true, 20), (106, true, 20), (107, false, 10), (108, true, 10), (109, false, 112), (110, false, 30), (111, true, 35), (112, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse17)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (5, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (18, true, 70), (19, true, 70), (21, true, 10), (22, true, 35), (23, true, 35), (24, true, 35), (26, true, 10), (27, true, 10), (28, true, 10), (30, true, 10), (32, true, 10), (33, true, 40), (34, true, 40), (36, true, 70), (37, true, 35), (38, true, 50), (39, true, 35), (40, true, 35), (43, true, 70), (44, true, 570), (46, true, 10), (47, true, 10), (49, true, 10), (51, true, 10), (53, true, 10), (55, true, 80), (56, true, 42), (57, true, 42), (58, true, 21), (59, true, 35), (60, true, 35), (61, true, 35), (62, true, 70), (65, true, 42), (66, true, 42), (67, true, 21), (68, true, 7), (69, true, 77), (70, true, 10), (72, true, 10), (74, true, 10), (76, true, 10), (78, true, 80), (79, true, 10), (80, true, 10), (82, true, 10), (83, true, 80), (84, true, 10), (87, true, 10), (89, true, 80), (91, true, 10), (93, true, 80), (95, true, 80), (96, true, 10), (97, true, 25), (98, true, 70), (102, true, 60), (103, true, 70), (104, true, 70), (105, true, 70), (106, true, 70), (108, true, 70), (109, false, 50), (112, true, 70), (113, false, 570)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse17_subset r hr


end ProofLab.Erdos1011N41
