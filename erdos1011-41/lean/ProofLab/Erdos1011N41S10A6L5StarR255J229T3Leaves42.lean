import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse42)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 5), (3, true, 6), (5, true, 6), (8, true, 1), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 6), (18, true, 6), (20, true, 1), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 6), (25, true, 43), (27, true, 6), (28, true, 6), (30, true, 6), (32, true, 6), (33, true, 6), (35, true, 6), (37, true, 6), (38, true, 5), (40, true, 12), (42, true, 9), (43, true, 9), (44, true, 9), (45, true, 3), (49, true, 12), (51, true, 12), (52, true, 12), (54, true, 5), (55, true, 1), (57, true, 4), (58, true, 5), (62, true, 5), (63, true, 5), (66, true, 2), (67, true, 1), (71, true, 6), (72, true, 1), (73, true, 6), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 6), (80, true, 6), (81, true, 6), (83, true, 6), (85, true, 6), (86, false, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse42_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse42)
    (cert := [(0, true, 210), (3, true, 210), (4, true, 210), (6, true, 210), (7, true, 210), (9, true, 210), (10, true, 210), (12, true, 210), (13, true, 140), (14, true, 140), (16, true, 70), (17, true, 140), (19, true, 70), (21, true, 180), (24, true, 210), (26, true, 140), (27, true, 210), (28, true, 140), (29, true, 70), (31, true, 490), (34, true, 70), (35, true, 210), (36, true, 210), (37, true, 210), (38, true, 180), (39, true, 14), (40, true, 154), (41, true, 182), (43, true, 84), (44, true, 154), (45, true, 112), (46, true, 84), (47, true, 224), (48, true, 140), (50, true, 350), (53, true, 280), (54, true, 180), (56, true, 180), (58, true, 180), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 90), (63, true, 30), (64, true, 120), (65, true, 30), (66, true, 20), (68, true, 15), (69, true, 70), (70, true, 210), (71, true, 210), (72, true, 210), (74, true, 210), (76, true, 210), (77, true, 210), (78, true, 210), (80, true, 210), (81, true, 210), (83, true, 210), (85, true, 420), (87, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse42_subset r hr


end ProofLab.Erdos1011N41
