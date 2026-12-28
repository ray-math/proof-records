import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse6)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (23, true, 10), (26, true, 10), (27, true, 5), (28, true, 10), (29, true, 5), (30, true, 5), (31, true, 10), (32, true, 60), (40, true, 10), (42, true, 6), (43, true, 6), (44, true, 3), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 10), (49, true, 6), (50, true, 6), (51, true, 3), (52, true, 1), (53, true, 11), (60, true, 10), (64, true, 10), (68, true, 10), (71, true, 10), (73, true, 10), (76, true, 5), (78, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (89, true, 10), (94, true, 10), (95, true, 10), (96, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse6)
    (cert := [(2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (11, true, 110), (12, true, 110), (14, true, 10), (15, true, 55), (16, true, 55), (17, true, 55), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (24, true, 20), (25, true, 100), (26, true, 110), (27, true, 55), (28, true, 100), (29, true, 55), (30, true, 55), (31, true, 110), (33, true, 110), (34, true, 10), (35, true, 810), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (41, true, 120), (42, true, 66), (43, true, 66), (44, true, 33), (45, true, 55), (46, true, 55), (47, true, 55), (48, true, 110), (49, true, 66), (50, true, 66), (51, true, 33), (52, true, 11), (53, true, 121), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 60), (59, true, 60), (61, true, 10), (62, true, 10), (63, true, 10), (65, true, 120), (66, true, 10), (67, true, 10), (69, true, 120), (70, true, 10), (72, true, 120), (74, true, 120), (75, true, 10), (76, true, 45), (77, true, 110), (78, true, 110), (79, true, 110), (82, true, 100), (83, true, 110), (84, true, 110), (85, true, 110), (89, true, 110), (94, true, 110), (95, true, 100), (96, true, 110), (97, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse6_subset r hr


end ProofLab.Erdos1011N41
