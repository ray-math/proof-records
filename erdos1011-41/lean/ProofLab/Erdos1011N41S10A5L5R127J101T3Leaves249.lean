import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse249

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf498 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse249)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (3, true, 72), (4, true, 72), (5, true, 72), (6, true, 54), (7, true, 72), (8, true, 54), (9, true, 126), (10, true, 126), (11, true, 126), (12, true, 126), (13, true, 126), (14, true, 36), (15, true, 18), (16, true, 72), (17, true, 126), (18, true, 126), (19, true, 72), (20, true, 810), (22, true, 126), (24, true, 126), (25, true, 126), (26, true, 126), (28, true, 126), (30, true, 126), (32, true, 36), (33, true, 72), (34, true, 18), (35, true, 126), (38, true, 6), (39, true, 120), (40, true, 100), (41, true, 26), (42, true, 54), (43, true, 72), (44, true, 126), (47, true, 126), (48, true, 126), (49, true, 126), (50, true, 92), (51, true, 140), (52, true, 20), (56, true, 126), (57, true, 20), (58, true, 46), (59, true, 20), (60, true, 20), (61, true, 146), (62, true, 74), (63, true, 146), (64, true, 54), (65, true, 252), (66, true, 108), (67, true, 18), (68, true, 126), (69, true, 126), (70, true, 54), (71, true, 72), (72, true, 126), (74, true, 126), (75, true, 63), (77, true, 72), (78, true, 72), (79, true, 72), (80, true, 72), (81, true, 72), (82, true, 72), (84, false, 540), (86, true, 72), (87, false, 1188), (88, true, 72), (89, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse249_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf499 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse249)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 126), (9, true, 126), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 126), (16, true, 126), (17, true, 126), (18, true, 126), (19, true, 198), (21, true, 198), (23, true, 126), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 54), (29, true, 72), (31, true, 126), (32, true, 108), (34, true, 18), (36, true, 54), (37, true, 72), (38, true, 66), (39, true, 132), (40, true, 110), (41, true, 88), (43, true, 198), (44, true, 126), (45, true, 54), (46, true, 72), (48, true, 126), (49, true, 126), (50, true, 220), (51, true, 154), (52, true, 22), (53, true, 36), (54, true, 18), (55, true, 72), (57, true, 22), (58, true, 110), (59, true, 22), (60, true, 22), (61, true, 220), (62, true, 22), (63, true, 220), (65, true, 396), (67, true, 198), (68, true, 126), (69, true, 126), (70, true, 126), (73, true, 126), (74, true, 126), (75, true, 27), (76, true, 72), (77, true, 198), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (84, false, 594), (86, true, 198), (87, false, 1062), (88, true, 198), (89, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse249_subset r hr


end ProofLab.Erdos1011N41
