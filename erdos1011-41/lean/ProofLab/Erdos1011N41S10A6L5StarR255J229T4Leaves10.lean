import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse10)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 8), (11, true, 7), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 4), (24, true, 7), (25, true, 10), (26, true, 5), (27, true, 55), (29, true, 5), (30, true, 5), (32, true, 10), (33, true, 10), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 11), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 6), (45, true, 6), (46, true, 3), (47, true, 1), (48, true, 11), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 10), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 11), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 11), (64, true, 1), (65, true, 1), (67, true, 11), (68, true, 1), (69, true, 3), (71, true, 8), (72, true, 11), (74, true, 1), (75, true, 4), (77, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 9), (88, true, 10), (91, true, 20), (92, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse10)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (24, true, 10), (25, true, 10), (26, true, 5), (28, true, 10), (29, true, 5), (30, true, 5), (31, true, 60), (32, true, 10), (33, true, 10), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 6), (45, true, 6), (46, true, 3), (47, true, 1), (48, true, 11), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 10), (58, true, 10), (63, true, 10), (66, true, 10), (70, true, 10), (73, true, 10), (75, true, 5), (76, true, 10), (77, true, 10), (78, true, 10), (80, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (88, true, 10), (91, true, 20), (92, true, 10), (93, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse10_subset r hr


end ProofLab.Erdos1011N41
