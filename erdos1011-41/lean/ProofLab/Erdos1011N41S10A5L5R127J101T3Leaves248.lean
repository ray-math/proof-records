import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse248

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf496 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse248)
    (cert := [(1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (10, true, 126), (11, true, 126), (13, true, 198), (14, true, 198), (16, true, 198), (17, true, 126), (19, true, 126), (22, true, 126), (24, true, 126), (27, true, 198), (28, true, 198), (29, true, 198), (31, true, 126), (32, true, 198), (35, true, 198), (36, true, 198), (38, true, 126), (40, true, 72), (41, true, 54), (43, true, 126), (45, true, 126), (47, true, 66), (48, true, 132), (49, true, 110), (51, true, 88), (53, true, 198), (54, true, 126), (57, true, 126), (58, true, 72), (59, true, 18), (60, true, 36), (61, true, 72), (62, true, 54), (63, true, 220), (64, true, 154), (65, true, 22), (68, true, 126), (69, true, 22), (70, true, 110), (71, true, 22), (72, true, 22), (73, true, 220), (74, true, 22), (75, true, 220), (78, true, 396), (80, true, 198), (81, true, 126), (83, true, 126), (85, true, 72), (87, true, 18), (88, true, 36), (90, true, 126), (92, true, 126), (94, true, 27), (95, true, 72), (96, true, 198), (98, true, 198), (99, true, 198), (100, true, 198), (101, true, 198), (102, true, 198), (104, false, 594), (106, false, 1062), (107, true, 198), (108, true, 198), (109, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse248_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf497 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse248)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (11, true, 6), (12, true, 6), (15, true, 6), (16, true, 6), (18, true, 6), (20, true, 3), (21, true, 3), (23, true, 6), (25, true, 6), (26, true, 39), (30, true, 6), (33, true, 6), (34, true, 3), (35, true, 3), (36, true, 6), (37, true, 6), (39, true, 6), (42, true, 6), (44, true, 3), (46, true, 3), (47, true, 1), (48, true, 5), (50, true, 4), (51, true, 2), (52, true, 3), (53, true, 3), (55, true, 6), (56, true, 6), (59, true, 6), (62, true, 6), (64, true, 6), (65, true, 5), (66, true, 1), (67, true, 6), (69, true, 4), (70, true, 1), (72, true, 7), (74, true, 4), (75, true, 7), (76, true, 1), (77, true, 2), (78, true, 12), (79, true, 6), (82, true, 6), (84, true, 6), (86, true, 6), (89, true, 3), (91, true, 3), (93, true, 6), (94, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (104, false, 27), (106, true, 3), (107, false, 57), (108, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse248_subset r hr


end ProofLab.Erdos1011N41
