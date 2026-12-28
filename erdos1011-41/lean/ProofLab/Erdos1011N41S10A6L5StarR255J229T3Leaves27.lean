import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse27)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 5), (15, true, 5), (17, true, 5), (19, true, 10), (23, true, 10), (24, true, 5), (25, true, 10), (26, true, 5), (28, true, 5), (30, true, 10), (31, true, 60), (35, true, 10), (38, true, 6), (39, true, 6), (40, true, 3), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 1), (45, true, 11), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 10), (53, true, 10), (54, true, 10), (58, true, 10), (60, true, 10), (62, true, 10), (66, true, 5), (67, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (76, true, 10), (77, true, 10), (79, true, 10), (83, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse27_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse27)
    (cert := [(1, true, 14), (2, true, 14), (3, true, 14), (5, true, 14), (7, true, 14), (8, true, 14), (9, true, 84), (10, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 6), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (32, true, 154), (33, true, 70), (34, true, 70), (36, true, 12), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 21), (42, true, 28), (46, true, 28), (48, true, 28), (51, true, 28), (52, true, 12), (55, true, 10), (56, true, 2), (57, true, 12), (59, true, 12), (61, true, 8), (63, true, 4), (64, true, 6), (65, true, 1), (67, true, 14), (69, true, 14), (70, true, 14), (71, true, 14), (72, true, 14), (73, true, 14), (74, true, 14), (76, true, 14), (77, true, 14), (79, true, 14), (81, false, 70), (83, true, 154), (84, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse27_subset r hr


end ProofLab.Erdos1011N41
