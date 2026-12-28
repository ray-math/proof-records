import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse311

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf622 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse311)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 144), (7, true, 36), (8, true, 108), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 36), (13, true, 54), (14, true, 54), (16, true, 144), (17, true, 108), (18, true, 36), (19, true, 144), (20, true, 198), (21, true, 1242), (23, true, 198), (24, true, 144), (26, true, 198), (27, true, 198), (28, true, 198), (30, true, 144), (32, true, 144), (34, true, 90), (35, true, 54), (36, true, 144), (39, true, 66), (40, true, 132), (41, true, 110), (42, true, 88), (43, true, 198), (45, true, 144), (47, true, 144), (48, true, 90), (50, true, 54), (53, true, 144), (54, true, 220), (55, true, 154), (56, true, 22), (58, true, 144), (59, true, 22), (60, true, 110), (61, true, 22), (62, true, 22), (63, true, 220), (64, true, 22), (65, true, 220), (66, true, 396), (67, true, 198), (69, true, 144), (70, true, 144), (72, true, 144), (73, true, 144), (75, true, 90), (76, true, 54), (77, true, 45), (78, true, 54), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (87, false, 792), (88, true, 198), (89, true, 198), (91, true, 198), (92, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse311_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf623 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse311)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 48), (8, true, 48), (9, true, 126), (10, true, 126), (11, true, 126), (12, true, 18), (13, true, 30), (15, true, 18), (16, true, 30), (17, true, 42), (18, true, 6), (19, true, 48), (20, true, 126), (22, true, 126), (23, true, 126), (25, true, 48), (26, true, 126), (27, true, 126), (28, true, 126), (29, true, 18), (31, true, 30), (33, true, 48), (34, true, 48), (37, true, 30), (38, true, 18), (39, true, 42), (40, true, 84), (41, true, 70), (42, true, 56), (43, true, 126), (44, true, 48), (46, true, 48), (48, true, 6), (49, true, 30), (51, true, 12), (52, true, 48), (54, true, 140), (55, true, 98), (56, true, 14), (57, true, 48), (59, true, 14), (60, true, 70), (61, true, 14), (62, true, 14), (63, true, 140), (64, true, 14), (65, true, 140), (66, true, 252), (67, true, 126), (68, true, 48), (71, true, 48), (72, true, 48), (74, true, 48), (75, true, 48), (78, true, 48), (79, true, 15), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (85, true, 126), (87, false, 504), (88, true, 126), (89, true, 126), (91, true, 126), (92, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse311_subset r hr


end ProofLab.Erdos1011N41
