import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse293

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf586 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse293)
    (cert := [(1, true, 126), (4, true, 126), (7, true, 126), (10, true, 126), (11, true, 126), (13, true, 126), (14, true, 42), (15, true, 6), (16, true, 48), (18, true, 126), (19, true, 126), (20, true, 126), (21, true, 48), (23, true, 48), (25, true, 18), (26, true, 30), (28, true, 48), (31, true, 126), (32, true, 48), (34, true, 126), (35, true, 126), (37, true, 126), (38, true, 48), (40, true, 48), (43, true, 48), (44, true, 18), (45, true, 30), (47, true, 126), (49, true, 126), (50, true, 126), (52, true, 30), (53, true, 18), (55, true, 48), (57, true, 48), (58, true, 48), (59, true, 140), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 70), (64, true, 48), (65, true, 14), (66, true, 14), (67, true, 14), (69, true, 140), (70, true, 70), (71, true, 14), (72, true, 140), (74, true, 252), (77, true, 126), (79, true, 48), (80, true, 18), (81, true, 30), (83, true, 12), (85, true, 36), (86, true, 48), (89, true, 12), (90, true, 36), (92, true, 48), (93, true, 15), (94, true, 126), (96, true, 126), (97, true, 126), (98, true, 126), (99, true, 126), (100, true, 126), (103, true, 126), (104, true, 126), (107, true, 126), (109, false, 630), (111, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse293_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf587 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse293)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 12), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (27, true, 2), (29, true, 2), (30, true, 20), (32, true, 2), (33, true, 12), (36, true, 2), (37, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (56, true, 2), (58, true, 2), (59, true, 4), (64, true, 2), (67, true, 2), (68, true, 2), (73, true, 2), (75, true, 4), (76, true, 2), (78, true, 2), (82, true, 2), (84, true, 2), (87, true, 2), (88, true, 2), (91, true, 1), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (99, true, 2), (100, true, 2), (103, true, 2), (106, true, 8), (107, true, 2), (110, false, 20), (111, false, 14), (112, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse293_subset r hr


end ProofLab.Erdos1011N41
