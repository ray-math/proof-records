import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse28)
    (cert := [(2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (7, true, 42), (9, true, 42), (10, true, 168), (11, true, 42), (12, true, 42), (13, true, 28), (14, true, 28), (15, true, 14), (16, true, 28), (18, true, 14), (20, true, 36), (21, true, 42), (22, true, 28), (23, true, 42), (25, true, 28), (26, true, 14), (27, true, 28), (28, true, 14), (29, true, 294), (30, true, 126), (31, true, 126), (34, true, 42), (35, true, 42), (36, true, 36), (37, true, 14), (38, true, 14), (39, true, 42), (40, true, 70), (41, true, 56), (43, true, 70), (46, true, 28), (48, true, 28), (49, true, 36), (53, true, 30), (54, true, 6), (55, true, 6), (56, true, 12), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 36), (63, true, 36), (65, true, 4), (67, true, 3), (68, true, 14), (70, true, 42), (72, true, 42), (73, true, 42), (74, true, 42), (75, true, 42), (76, true, 42), (77, true, 42), (79, true, 42), (80, true, 42), (82, true, 294), (83, false, 126), (87, true, 84), (88, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse28_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse28)
    (cert := [(0, true, 210), (1, true, 210), (6, true, 210), (7, true, 210), (8, true, 210), (9, true, 210), (10, true, 210), (11, true, 210), (12, true, 210), (13, true, 140), (14, true, 140), (15, true, 70), (16, true, 140), (17, true, 70), (19, true, 150), (20, true, 30), (21, true, 210), (22, true, 140), (23, true, 210), (24, true, 490), (26, true, 70), (27, true, 140), (28, true, 70), (32, true, 210), (33, true, 210), (36, true, 180), (38, true, 154), (39, true, 196), (40, true, 350), (41, true, 280), (42, true, 154), (43, true, 98), (44, true, 98), (45, true, 84), (46, true, 224), (47, true, 84), (48, true, 56), (50, true, 60), (51, true, 120), (52, true, 180), (55, true, 30), (56, true, 60), (57, true, 90), (61, true, 180), (62, true, 150), (64, true, 30), (65, true, 5), (66, true, 30), (68, true, 70), (69, true, 210), (70, true, 210), (71, true, 210), (74, true, 210), (75, true, 210), (76, true, 210), (77, true, 210), (79, true, 210), (80, true, 210), (86, true, 210), (88, true, 210), (89, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse28_subset r hr


end ProofLab.Erdos1011N41
