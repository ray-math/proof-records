import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse271

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf542 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse271)
    (cert := [(1, true, 126), (2, true, 126), (5, true, 126), (6, true, 126), (9, true, 126), (10, true, 126), (14, true, 48), (15, true, 48), (18, true, 126), (19, true, 84), (21, true, 42), (22, true, 126), (23, true, 36), (24, true, 12), (25, true, 30), (27, true, 18), (28, true, 30), (29, true, 18), (30, true, 48), (31, true, 126), (32, true, 126), (34, true, 30), (35, true, 18), (37, true, 126), (38, true, 56), (39, true, 70), (40, true, 126), (42, true, 48), (43, true, 48), (44, true, 24), (45, true, 12), (46, true, 12), (48, true, 48), (50, true, 14), (51, true, 112), (52, true, 56), (53, true, 70), (54, true, 126), (56, true, 48), (58, true, 48), (60, true, 48), (62, true, 48), (63, true, 140), (64, true, 14), (65, true, 98), (67, true, 6), (68, true, 42), (69, true, 84), (71, true, 140), (72, true, 28), (73, true, 14), (74, true, 140), (76, true, 252), (77, true, 126), (78, true, 48), (79, true, 48), (80, true, 48), (81, true, 48), (83, true, 48), (84, true, 48), (85, true, 15), (86, true, 126), (87, true, 126), (88, true, 126), (89, true, 126), (90, true, 126), (91, true, 126), (93, true, 126), (94, true, 126), (96, false, 504), (98, true, 126), (99, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse271_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf543 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse271)
    (cert := [(0, true, 120), (1, true, 120), (3, true, 120), (4, true, 120), (5, true, 120), (6, true, 120), (7, true, 100), (8, true, 120), (9, true, 120), (10, true, 120), (11, true, 120), (12, true, 89), (13, true, 20), (14, true, 31), (15, true, 4), (16, true, 27), (17, true, 40), (18, true, 100), (19, true, 120), (20, true, 20), (22, true, 140), (23, true, 31), (25, true, 8), (26, true, 23), (29, true, 31), (30, true, 31), (33, true, 1029), (35, true, 31), (36, true, 20), (37, true, 120), (39, true, 140), (40, true, 120), (41, true, 20), (42, true, 31), (43, true, 31), (44, true, 31), (47, true, 31), (49, true, 20), (51, true, 120), (53, true, 140), (54, true, 140), (55, true, 31), (57, true, 15), (58, true, 16), (59, true, 31), (61, true, 31), (63, true, 60), (65, true, 120), (66, true, 100), (67, true, 27), (68, true, 4), (70, true, 280), (75, true, 140), (76, true, 280), (77, true, 140), (78, true, 31), (79, true, 31), (80, true, 31), (81, true, 4), (82, true, 27), (83, true, 31), (84, true, 31), (85, true, 39), (86, true, 120), (87, true, 120), (88, true, 120), (89, true, 120), (90, true, 120), (91, true, 120), (92, false, 120), (93, true, 120), (94, true, 120), (95, false, 89), (96, false, 580), (99, false, 1029)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse271_subset r hr


end ProofLab.Erdos1011N41
