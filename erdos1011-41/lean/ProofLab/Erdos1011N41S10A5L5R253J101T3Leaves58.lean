import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse58

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf116 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse58)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (7, true, 2), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (14, true, 10), (17, true, 6), (18, true, 4), (20, true, 10), (21, true, 8), (26, true, 10), (27, true, 10), (28, true, 2), (30, true, 4), (31, true, 6), (33, true, 8), (34, true, 2), (36, true, 8), (40, true, 10), (41, true, 6), (42, true, 4), (43, true, 10), (44, true, 6), (45, true, 4), (47, true, 10), (49, true, 2), (50, true, 12), (51, true, 2), (52, true, 8), (53, true, 8), (55, true, 2), (56, true, 2), (57, true, 4), (60, true, 2), (61, true, 6), (64, true, 8), (65, true, 8), (67, true, 10), (69, true, 20), (72, true, 10), (74, true, 10), (76, true, 3), (77, true, 2), (79, true, 10), (80, true, 10), (81, true, 8), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 2), (94, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse58_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf117 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse58)
    (cert := [(0, true, 2), (3, true, 14), (4, true, 2), (5, true, 7), (6, true, 7), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 9), (15, true, 16), (16, true, 14), (18, true, 18), (19, true, 16), (20, true, 16), (22, true, 16), (23, true, 16), (24, true, 12), (25, true, 2), (26, true, 18), (27, true, 16), (29, true, 4), (30, true, 10), (31, true, 18), (32, true, 16), (34, true, 16), (35, true, 16), (36, true, 16), (37, true, 16), (38, true, 6), (39, true, 8), (40, true, 18), (42, true, 32), (46, true, 64), (48, true, 32), (52, true, 64), (53, true, 16), (54, true, 16), (58, true, 32), (59, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (66, true, 32), (68, true, 32), (70, true, 64), (71, true, 2), (73, true, 34), (74, true, 16), (75, true, 16), (76, true, 16), (78, true, 9), (79, true, 9), (80, true, 16), (81, true, 16), (82, true, 7), (83, true, 16), (84, true, 16), (86, true, 16), (95, false, 416)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse58_subset r hr


end ProofLab.Erdos1011N41
