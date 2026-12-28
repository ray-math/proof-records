import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse30)
    (cert := [(1, true, 42), (2, true, 42), (3, true, 42), (5, true, 42), (6, true, 42), (8, true, 42), (9, true, 168), (10, true, 42), (11, true, 42), (15, true, 28), (16, true, 28), (17, true, 14), (18, true, 28), (19, true, 14), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 18), (24, true, 42), (25, true, 28), (26, true, 42), (27, true, 28), (28, true, 14), (29, true, 28), (30, true, 56), (32, true, 294), (33, true, 126), (34, true, 126), (36, true, 42), (38, true, 36), (39, true, 14), (40, true, 14), (41, true, 42), (43, true, 70), (47, true, 56), (49, true, 70), (51, true, 42), (52, true, 14), (53, true, 36), (56, true, 30), (57, true, 6), (58, true, 36), (59, true, 36), (62, true, 24), (63, true, 12), (64, true, 1), (65, true, 6), (66, true, 14), (67, true, 42), (69, true, 42), (70, true, 42), (71, true, 42), (72, true, 42), (73, true, 42), (74, true, 42), (76, true, 42), (78, true, 42), (79, true, 42), (80, false, 126), (81, false, 126), (83, true, 42), (84, true, 294)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse30_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse30)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (18, true, 5), (21, true, 10), (24, true, 10), (25, true, 5), (26, true, 10), (27, true, 5), (29, true, 5), (31, true, 60), (35, true, 10), (37, true, 10), (39, true, 6), (40, true, 6), (41, true, 3), (42, true, 6), (43, true, 6), (44, true, 3), (45, true, 1), (46, true, 11), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 10), (54, true, 10), (55, true, 10), (58, true, 10), (60, true, 10), (61, true, 10), (66, true, 5), (67, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (78, true, 10), (79, true, 10), (82, true, 10), (83, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse30_subset r hr


end ProofLab.Erdos1011N41
