import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse63

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(68, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(68, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse63)
    (cert := [(0, true, 49), (1, true, 14), (2, true, 14), (4, true, 14), (6, true, 12), (7, true, 21), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 7), (12, true, 7), (13, true, 7), (15, true, 35), (16, true, 7), (18, true, 2), (21, true, 2), (28, true, 14), (30, true, 2), (31, true, 49), (32, true, 56), (33, true, 2), (35, true, 2), (37, true, 42), (43, true, 14), (44, true, 2), (46, true, 2), (47, true, 4), (48, true, 12), (51, true, 2), (52, true, 12), (53, true, 4), (59, true, 14), (64, true, 14), (67, true, 14), (68, true, 14), (70, true, 14), (71, true, 2), (73, true, 6), (74, true, 10), (77, true, 2), (78, true, 5), (79, true, 49), (80, true, 35), (81, true, 42), (82, true, 56), (83, true, 49), (85, true, 49), (86, true, 56), (87, true, 42), (90, true, 14), (91, true, 15), (93, true, 14), (94, true, 19), (95, true, 14), (96, true, 56), (98, true, 49), (99, true, 56), (100, true, 56), (101, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse63_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(69, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(69, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse63)
    (cert := [(2, true, 1), (3, true, 2), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (14, true, 1), (17, true, 2), (19, true, 1), (20, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (29, true, 1), (31, true, 2), (34, true, 1), (36, true, 1), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 1), (45, true, 2), (46, true, 1), (49, true, 1), (50, true, 2), (51, true, 1), (53, true, 2), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 4), (65, true, 2), (66, true, 4), (69, true, 4), (70, true, 4), (71, true, 1), (72, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (80, true, 1), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, false, 26), (91, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse63_subset r hr


end ProofLab.Erdos1011N41
