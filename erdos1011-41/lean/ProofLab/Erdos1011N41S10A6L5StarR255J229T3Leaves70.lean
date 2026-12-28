import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse70

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf140 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse70)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 6), (14, true, 2), (15, true, 2), (16, true, 10), (17, true, 10), (18, true, 5), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 6), (26, true, 2), (27, true, 2), (28, true, 60), (30, true, 10), (31, true, 10), (32, true, 10), (34, true, 10), (35, true, 5), (36, true, 10), (38, true, 5), (42, true, 20), (45, true, 20), (46, true, 2), (48, true, 22), (49, true, 50), (53, true, 20), (54, true, 5), (55, true, 5), (59, true, 5), (62, true, 5), (63, true, 5), (65, true, 5), (68, true, 10), (69, true, 10), (70, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (78, true, 10), (79, true, 10), (82, true, 20), (84, true, 15), (86, true, 50), (87, true, 10), (90, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse70_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf141 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse70)
    (cert := [(0, true, 12), (1, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (11, true, 6), (12, true, 6), (16, true, 6), (19, true, 2), (20, true, 8), (21, true, 12), (22, true, 6), (23, true, 2), (24, true, 6), (28, true, 6), (29, true, 24), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (36, true, 12), (37, true, 10), (39, true, 6), (40, true, 6), (41, true, 18), (43, true, 6), (44, true, 6), (45, true, 6), (47, true, 12), (50, true, 6), (51, true, 30), (52, true, 12), (54, true, 10), (56, true, 10), (57, true, 6), (58, true, 2), (59, true, 2), (60, true, 6), (61, true, 4), (64, true, 10), (66, true, 5), (67, true, 1), (68, true, 12), (69, true, 12), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 12), (76, true, 12), (78, true, 12), (79, true, 2), (82, true, 24), (83, true, 12), (84, true, 12), (87, true, 12), (88, true, 6), (89, true, 6), (90, true, 18), (91, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse70_subset r hr


end ProofLab.Erdos1011N41
