import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse21)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (15, true, 10), (16, true, 35), (17, true, 35), (18, true, 35), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 40), (25, true, 40), (26, true, 70), (27, true, 35), (28, true, 250), (29, true, 35), (30, true, 35), (31, true, 370), (34, true, 70), (35, true, 10), (38, true, 10), (39, true, 10), (41, true, 10), (43, true, 10), (45, true, 80), (47, true, 42), (48, true, 42), (49, true, 21), (50, true, 35), (51, true, 35), (52, true, 35), (53, true, 70), (54, true, 42), (55, true, 42), (56, true, 21), (57, true, 7), (58, true, 77), (60, true, 10), (61, true, 10), (63, true, 10), (65, true, 10), (67, true, 80), (69, true, 10), (71, true, 10), (72, true, 10), (73, true, 80), (74, true, 10), (76, true, 10), (78, true, 80), (80, true, 10), (82, true, 80), (84, true, 80), (86, true, 10), (87, true, 25), (88, true, 70), (89, true, 60), (90, true, 70), (91, true, 70), (92, true, 70), (93, true, 70), (95, true, 70), (96, false, 250), (99, false, 370), (100, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse21)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (13, true, 70), (14, true, 70), (15, true, 10), (16, true, 35), (17, true, 35), (18, true, 35), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 40), (25, true, 40), (26, true, 70), (27, true, 35), (28, true, 50), (29, true, 35), (30, true, 35), (32, true, 70), (33, true, 570), (36, true, 10), (37, true, 10), (40, true, 10), (42, true, 10), (44, true, 10), (46, true, 80), (47, true, 42), (48, true, 42), (49, true, 21), (50, true, 35), (51, true, 35), (52, true, 35), (53, true, 70), (54, true, 42), (55, true, 42), (56, true, 21), (57, true, 7), (58, true, 77), (59, true, 10), (62, true, 10), (64, true, 10), (66, true, 10), (68, true, 80), (69, true, 10), (70, true, 10), (72, true, 10), (73, true, 80), (75, true, 10), (77, true, 10), (79, true, 80), (81, true, 10), (83, true, 80), (85, true, 80), (86, true, 10), (87, true, 25), (88, true, 70), (89, true, 60), (90, true, 70), (91, true, 70), (92, true, 70), (93, true, 70), (95, true, 70), (96, false, 50), (99, true, 70), (100, false, 570)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse21_subset r hr


end ProofLab.Erdos1011N41
