import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse85

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf170 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse85)
    (cert := [(0, true, 14), (2, true, 6), (3, true, 6), (4, true, 5), (5, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 8), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 14), (17, true, 6), (18, true, 14), (19, true, 3), (20, true, 14), (21, true, 3), (22, true, 6), (23, true, 3), (24, true, 14), (26, true, 14), (27, true, 6), (28, true, 14), (30, true, 1), (31, true, 3), (32, true, 5), (33, true, 14), (35, true, 3), (37, true, 6), (38, true, 1), (39, true, 2), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (45, true, 6), (46, true, 6), (49, true, 6), (51, true, 6), (52, true, 4), (53, true, 2), (54, true, 2), (55, true, 4), (56, true, 3), (57, true, 14), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 14), (62, true, 14), (63, true, 14), (64, true, 14), (65, true, 14), (66, true, 6), (67, true, 14), (69, true, 14), (70, true, 14), (71, true, 6), (72, true, 14), (73, true, 14), (74, true, 14), (76, true, 14), (77, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse85_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf171 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse85)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (17, true, 10), (19, true, 5), (21, true, 5), (22, true, 10), (23, true, 5), (24, true, 10), (25, true, 50), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 6), (31, true, 6), (32, true, 3), (33, true, 10), (34, true, 10), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 1), (45, true, 11), (47, true, 10), (48, true, 10), (50, true, 10), (52, true, 10), (55, true, 10), (56, true, 5), (58, true, 10), (60, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (71, true, 10), (72, true, 10), (73, true, 20), (74, true, 20), (76, true, 10), (78, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse85_subset r hr


end ProofLab.Erdos1011N41
