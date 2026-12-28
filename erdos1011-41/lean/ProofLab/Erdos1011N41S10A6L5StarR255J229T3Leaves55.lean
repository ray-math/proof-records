import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse55

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf110 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse55)
    (cert := [(0, true, 12), (1, true, 12), (4, true, 12), (5, true, 12), (6, true, 10), (7, true, 2), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 12), (26, true, 10), (28, true, 12), (29, true, 86), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 12), (37, true, 12), (44, true, 10), (46, true, 24), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 6), (53, true, 24), (56, true, 24), (59, true, 24), (66, true, 10), (70, true, 10), (74, true, 10), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 4), (82, true, 2), (83, true, 8), (85, true, 5), (86, true, 1), (89, true, 12), (90, true, 12), (91, true, 12), (92, true, 2), (93, true, 12), (94, true, 12), (95, true, 12), (98, true, 12), (99, true, 12), (102, true, 12), (103, true, 12), (105, false, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse55_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf111 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse55)
    (cert := [(1, true, 110), (2, true, 110), (3, true, 110), (5, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 110), (12, true, 110), (13, true, 110), (14, true, 10), (15, true, 55), (16, true, 55), (18, true, 55), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 50), (27, true, 70), (28, true, 100), (30, true, 55), (31, true, 110), (32, true, 55), (34, true, 55), (36, true, 110), (37, true, 110), (38, true, 10), (39, true, 810), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 120), (45, true, 66), (46, true, 66), (47, true, 33), (49, true, 55), (50, true, 55), (51, true, 55), (52, true, 110), (54, true, 66), (55, true, 66), (56, true, 33), (57, true, 11), (58, true, 121), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 20), (65, true, 100), (67, true, 10), (68, true, 10), (69, true, 10), (71, true, 120), (72, true, 10), (73, true, 10), (75, true, 120), (76, true, 10), (81, true, 120), (84, true, 120), (87, true, 10), (88, true, 45), (89, true, 110), (91, true, 110), (92, true, 110), (93, true, 100), (94, true, 110), (95, true, 110), (96, true, 110), (98, true, 100), (99, true, 110), (102, true, 110), (103, true, 110), (106, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse55_subset r hr


end ProofLab.Erdos1011N41
