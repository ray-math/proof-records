import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse255

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf510 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse255)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 144), (7, true, 144), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 144), (13, true, 90), (14, true, 54), (16, true, 144), (17, true, 54), (18, true, 54), (19, true, 36), (20, true, 198), (21, true, 198), (22, true, 1242), (24, true, 144), (26, true, 198), (27, true, 198), (28, true, 198), (30, true, 144), (31, true, 18), (32, true, 18), (33, true, 108), (35, true, 144), (37, true, 144), (39, true, 66), (40, true, 132), (41, true, 110), (42, true, 88), (43, true, 198), (45, true, 144), (46, true, 144), (49, true, 144), (51, true, 144), (52, true, 220), (53, true, 154), (54, true, 22), (55, true, 108), (56, true, 36), (57, true, 22), (58, true, 110), (59, true, 22), (60, true, 22), (61, true, 220), (62, true, 22), (63, true, 220), (64, true, 396), (65, true, 198), (67, true, 144), (69, true, 144), (70, true, 54), (71, true, 90), (72, true, 144), (74, true, 144), (75, true, 45), (76, true, 54), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (85, false, 594), (86, true, 198), (87, true, 198), (89, true, 198), (90, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse255_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf511 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse255)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 48), (7, true, 48), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 12), (12, true, 36), (13, true, 18), (14, true, 30), (15, true, 18), (16, true, 30), (19, true, 48), (20, true, 126), (21, true, 126), (23, true, 126), (25, true, 48), (26, true, 126), (27, true, 126), (28, true, 126), (29, true, 48), (32, true, 18), (33, true, 30), (34, true, 48), (36, true, 36), (38, true, 12), (39, true, 42), (40, true, 84), (41, true, 70), (42, true, 56), (43, true, 126), (44, true, 48), (46, true, 48), (47, true, 18), (48, true, 30), (50, true, 48), (52, true, 140), (53, true, 98), (54, true, 14), (55, true, 42), (56, true, 6), (57, true, 14), (58, true, 70), (59, true, 14), (60, true, 14), (61, true, 140), (62, true, 14), (63, true, 140), (64, true, 252), (65, true, 126), (66, true, 48), (68, true, 48), (71, true, 48), (72, true, 48), (73, true, 48), (76, true, 48), (77, true, 15), (78, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (85, false, 378), (86, true, 126), (87, true, 126), (89, true, 126), (90, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse255_subset r hr


end ProofLab.Erdos1011N41
