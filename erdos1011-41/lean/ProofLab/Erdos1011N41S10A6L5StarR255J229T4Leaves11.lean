import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse11)
    (cert := [(0, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (14, true, 35), (15, true, 35), (16, true, 35), (24, true, 60), (25, true, 70), (26, true, 35), (27, true, 70), (28, true, 35), (29, true, 35), (30, true, 70), (33, true, 70), (34, true, 70), (41, true, 60), (42, true, 42), (43, true, 42), (44, true, 21), (45, true, 42), (46, true, 42), (47, true, 21), (48, true, 7), (49, true, 77), (50, true, 35), (51, true, 35), (52, true, 35), (54, true, 70), (61, true, 60), (65, true, 60), (69, true, 60), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 30), (77, true, 10), (78, true, 40), (79, true, 10), (81, true, 30), (82, true, 5), (83, true, 70), (84, true, 70), (85, true, 70), (87, true, 70), (89, true, 70), (90, true, 70), (91, true, 70), (95, true, 70), (98, true, 140), (99, true, 70), (100, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse11)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 5), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 45), (23, true, 20), (25, true, 60), (26, true, 30), (28, true, 30), (29, true, 30), (31, true, 60), (32, true, 60), (35, true, 5), (36, true, 435), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 65), (42, true, 36), (43, true, 36), (44, true, 18), (45, true, 30), (46, true, 30), (47, true, 30), (49, true, 60), (50, true, 36), (51, true, 36), (52, true, 18), (53, true, 6), (54, true, 66), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 15), (60, true, 50), (62, true, 5), (63, true, 5), (64, true, 5), (66, true, 65), (67, true, 5), (68, true, 5), (70, true, 65), (71, true, 5), (76, true, 65), (79, true, 65), (80, true, 5), (81, true, 25), (83, true, 60), (86, true, 60), (87, true, 55), (88, true, 60), (89, true, 60), (90, true, 60), (91, true, 60), (95, true, 60), (97, true, 120), (98, false, 435)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse11_subset r hr


end ProofLab.Erdos1011N41
