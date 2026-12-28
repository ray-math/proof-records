import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse68

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse68)
    (cert := [(1, true, 210), (2, true, 210), (3, true, 210), (6, true, 210), (7, true, 210), (9, true, 210), (10, true, 210), (14, true, 140), (15, true, 140), (16, true, 70), (17, true, 140), (18, true, 70), (24, true, 30), (25, true, 30), (26, true, 30), (27, true, 90), (29, true, 210), (30, true, 140), (31, true, 210), (32, true, 140), (33, true, 70), (34, true, 490), (36, true, 70), (37, true, 210), (38, true, 210), (39, true, 210), (47, true, 180), (48, true, 84), (49, true, 154), (50, true, 112), (51, true, 154), (52, true, 14), (53, true, 182), (54, true, 84), (55, true, 224), (56, true, 140), (58, true, 350), (62, true, 280), (68, true, 180), (72, true, 150), (73, true, 30), (76, true, 180), (79, true, 180), (81, true, 120), (82, true, 60), (84, true, 20), (85, true, 15), (87, true, 70), (88, true, 210), (90, true, 210), (91, true, 210), (92, true, 210), (93, true, 210), (94, true, 210), (95, true, 210), (96, true, 210), (98, true, 210), (99, true, 210), (102, true, 420), (103, true, 210), (106, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse68_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse68)
    (cert := [(0, true, 110), (2, true, 110), (3, true, 100), (4, true, 10), (5, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 110), (12, true, 110), (13, true, 10), (14, true, 55), (15, true, 55), (17, true, 55), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (25, true, 40), (28, true, 80), (29, true, 110), (30, true, 55), (31, true, 100), (32, true, 55), (35, true, 55), (38, true, 110), (40, true, 110), (41, true, 10), (42, true, 810), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 120), (48, true, 66), (49, true, 66), (50, true, 33), (51, true, 55), (52, true, 55), (53, true, 55), (55, true, 110), (57, true, 66), (58, true, 66), (59, true, 33), (60, true, 11), (61, true, 121), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 100), (68, true, 20), (69, true, 10), (70, true, 10), (71, true, 10), (73, true, 120), (74, true, 10), (75, true, 10), (77, true, 120), (78, true, 10), (80, true, 120), (83, true, 120), (86, true, 10), (87, true, 45), (89, true, 110), (90, true, 110), (92, true, 110), (93, true, 110), (94, true, 110), (95, true, 110), (96, true, 100), (98, true, 110), (99, true, 100), (102, true, 110), (104, true, 110), (107, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse68_subset r hr


end ProofLab.Erdos1011N41
