import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse12)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 8), (9, true, 2), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 6), (19, true, 4), (21, true, 2), (23, true, 10), (24, true, 5), (25, true, 70), (27, true, 5), (28, true, 5), (29, true, 10), (30, true, 10), (31, true, 2), (32, true, 10), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 12), (39, true, 6), (40, true, 6), (41, true, 3), (42, true, 6), (43, true, 6), (44, true, 3), (45, true, 1), (46, true, 11), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 10), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 12), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 12), (63, true, 2), (64, true, 2), (66, true, 12), (67, true, 2), (68, true, 2), (70, true, 10), (72, true, 12), (73, true, 2), (74, true, 3), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 8), (86, true, 10), (88, true, 20), (89, true, 10), (90, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse12)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (10, true, 35), (11, true, 35), (12, true, 35), (19, true, 10), (20, true, 20), (21, true, 10), (22, true, 20), (23, true, 70), (24, true, 35), (26, true, 70), (27, true, 35), (28, true, 35), (29, true, 70), (30, true, 70), (32, true, 70), (38, true, 60), (39, true, 42), (40, true, 42), (41, true, 21), (42, true, 42), (43, true, 42), (44, true, 21), (45, true, 7), (46, true, 77), (47, true, 35), (48, true, 35), (49, true, 35), (50, true, 70), (56, true, 60), (60, true, 10), (62, true, 50), (65, true, 60), (69, true, 10), (70, true, 50), (71, true, 60), (74, true, 30), (75, true, 5), (76, true, 70), (77, true, 70), (78, true, 70), (79, true, 70), (80, true, 70), (81, true, 70), (82, true, 70), (86, true, 70), (88, true, 140), (89, true, 70), (90, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse12_subset r hr


end ProofLab.Erdos1011N41
