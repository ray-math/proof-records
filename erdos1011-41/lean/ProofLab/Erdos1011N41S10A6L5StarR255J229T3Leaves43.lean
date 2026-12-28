import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse43

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse43)
    (cert := [(1, true, 110), (2, true, 110), (3, true, 110), (5, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (12, true, 110), (13, true, 110), (14, true, 10), (15, true, 55), (16, true, 55), (17, true, 55), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 50), (25, true, 70), (26, true, 110), (27, true, 55), (28, true, 110), (29, true, 55), (30, true, 55), (31, true, 100), (33, true, 110), (34, true, 10), (35, true, 810), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (43, true, 120), (45, true, 66), (46, true, 66), (47, true, 33), (48, true, 55), (49, true, 55), (50, true, 55), (51, true, 110), (53, true, 66), (54, true, 66), (55, true, 33), (56, true, 11), (57, true, 121), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 20), (64, true, 100), (66, true, 10), (67, true, 10), (68, true, 10), (71, true, 120), (72, true, 10), (73, true, 10), (74, true, 120), (76, true, 10), (77, true, 120), (79, true, 120), (81, true, 10), (82, true, 45), (83, true, 110), (86, true, 110), (87, true, 110), (88, true, 100), (89, true, 110), (90, true, 110), (91, true, 110), (93, true, 110), (94, true, 110), (96, true, 100), (98, true, 110), (101, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse43_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse43)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (30, true, 1), (32, true, 1), (33, true, 1), (36, true, 1), (41, true, 1), (42, true, 1), (44, true, 19), (47, true, 3), (50, true, 3), (52, true, 2), (55, true, 3), (58, true, 2), (63, true, 1), (65, true, 1), (69, true, 1), (70, true, 1), (75, true, 2), (78, true, 2), (80, true, 2), (82, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (93, true, 1), (98, true, 2), (101, true, 1), (102, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse43_subset r hr


end ProofLab.Erdos1011N41
