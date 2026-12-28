import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse279

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf558 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse279)
    (cert := [(0, true, 126), (1, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 48), (9, true, 6), (10, true, 42), (11, true, 126), (13, true, 14), (15, true, 112), (17, true, 126), (18, true, 48), (21, true, 48), (23, true, 48), (25, true, 48), (28, true, 126), (29, true, 126), (30, true, 48), (32, true, 126), (33, true, 126), (35, true, 126), (37, true, 48), (38, true, 48), (40, true, 30), (41, true, 18), (44, true, 30), (45, true, 18), (47, true, 84), (48, true, 42), (49, true, 126), (51, true, 126), (52, true, 48), (55, true, 48), (56, true, 24), (58, true, 24), (60, true, 48), (61, true, 14), (62, true, 140), (63, true, 56), (64, true, 28), (65, true, 14), (68, true, 30), (69, true, 18), (71, true, 14), (72, true, 140), (75, true, 98), (76, true, 14), (77, true, 140), (78, true, 252), (79, true, 126), (80, true, 48), (82, true, 18), (83, true, 30), (85, true, 48), (87, true, 12), (88, true, 36), (89, true, 48), (91, true, 48), (92, true, 15), (93, true, 126), (94, true, 126), (95, true, 126), (97, true, 126), (98, true, 126), (100, true, 126), (101, true, 126), (106, false, 504), (107, true, 126), (110, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse279_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf559 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse279)
    (cert := [(1, true, 18), (2, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 6), (9, true, 6), (11, true, 16), (12, true, 2), (14, true, 18), (16, true, 18), (19, true, 6), (20, true, 6), (22, true, 6), (24, true, 6), (26, true, 18), (27, true, 18), (28, true, 18), (30, true, 6), (31, true, 18), (33, true, 16), (34, true, 2), (35, true, 18), (36, true, 6), (39, true, 6), (42, true, 6), (43, true, 6), (46, true, 18), (50, true, 18), (51, true, 18), (53, true, 6), (54, true, 6), (57, true, 6), (59, true, 6), (61, true, 4), (63, true, 2), (64, true, 10), (66, true, 20), (67, true, 6), (70, true, 4), (71, true, 2), (73, true, 10), (74, true, 20), (76, true, 2), (77, true, 20), (78, true, 36), (79, true, 18), (80, true, 6), (81, true, 6), (84, true, 6), (86, true, 6), (90, true, 6), (91, true, 6), (92, true, 3), (93, true, 18), (94, true, 18), (95, true, 18), (96, true, 18), (97, true, 18), (98, true, 18), (101, true, 18), (103, true, 18), (106, false, 72), (107, true, 18), (108, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse279_subset r hr


end ProofLab.Erdos1011N41
