import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse222

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf444 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse222)
    (cert := [(0, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 24), (8, true, 24), (9, true, 12), (10, true, 36), (12, true, 126), (13, true, 126), (15, true, 126), (17, true, 48), (18, true, 48), (21, true, 48), (22, true, 48), (26, true, 126), (27, true, 126), (28, true, 126), (29, true, 48), (30, true, 126), (34, true, 126), (35, true, 126), (36, true, 48), (39, true, 48), (41, true, 6), (43, true, 42), (45, true, 36), (47, true, 12), (49, true, 126), (50, true, 126), (52, true, 126), (54, true, 48), (55, true, 48), (58, true, 48), (60, true, 30), (61, true, 18), (62, true, 14), (63, true, 14), (64, true, 140), (65, true, 70), (67, true, 14), (69, true, 6), (70, true, 42), (71, true, 14), (72, true, 140), (73, true, 14), (74, true, 70), (75, true, 14), (76, true, 14), (77, true, 140), (78, true, 252), (79, true, 126), (81, true, 48), (82, true, 48), (84, true, 18), (85, true, 30), (88, true, 48), (90, true, 48), (91, true, 48), (92, true, 15), (93, true, 126), (95, true, 126), (96, true, 126), (97, true, 126), (98, true, 126), (100, true, 126), (102, true, 126), (104, false, 378), (106, true, 126), (107, true, 126), (108, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse222_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf445 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse222)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 48), (10, true, 48), (11, true, 126), (14, true, 126), (15, true, 126), (16, true, 30), (17, true, 18), (18, true, 48), (19, true, 6), (20, true, 42), (22, true, 48), (23, true, 126), (24, true, 126), (25, true, 126), (29, true, 48), (31, true, 126), (32, true, 42), (33, true, 84), (35, true, 126), (37, true, 18), (38, true, 30), (39, true, 24), (40, true, 24), (42, true, 30), (44, true, 18), (46, true, 48), (48, true, 56), (49, true, 70), (50, true, 56), (51, true, 70), (52, true, 126), (53, true, 48), (55, true, 36), (56, true, 12), (57, true, 48), (59, true, 36), (61, true, 12), (62, true, 14), (63, true, 84), (64, true, 140), (66, true, 14), (68, true, 48), (71, true, 98), (72, true, 14), (74, true, 140), (76, true, 14), (77, true, 140), (78, true, 252), (79, true, 126), (80, true, 48), (83, true, 48), (86, true, 48), (87, true, 48), (89, true, 48), (91, true, 48), (92, true, 15), (94, true, 126), (95, true, 126), (96, true, 126), (97, true, 126), (98, true, 126), (100, true, 126), (102, true, 126), (104, false, 378), (105, true, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse222_subset r hr


end ProofLab.Erdos1011N41
