import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse208

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf416 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse208)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 54), (21, true, 18), (23, true, 18), (24, true, 6), (25, true, 12), (26, true, 18), (27, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 8), (33, true, 10), (34, true, 8), (35, true, 10), (36, true, 18), (38, true, 18), (40, true, 18), (42, true, 18), (45, true, 18), (46, true, 2), (47, true, 12), (48, true, 20), (49, true, 2), (50, true, 18), (52, true, 14), (53, true, 2), (54, true, 20), (55, true, 2), (56, true, 20), (57, true, 36), (58, true, 18), (59, true, 18), (60, true, 18), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 9), (67, true, 18), (68, true, 18), (69, true, 18), (70, true, 18), (71, true, 18), (73, true, 18), (74, false, 36), (75, false, 162), (76, true, 18), (77, true, 18), (78, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse208_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf417 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse208)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 126), (7, true, 54), (8, true, 72), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 126), (13, true, 36), (14, true, 90), (15, true, 126), (16, true, 126), (17, true, 198), (18, true, 198), (20, true, 198), (22, true, 126), (23, true, 198), (24, true, 66), (25, true, 132), (26, true, 198), (27, true, 126), (28, true, 126), (30, true, 126), (31, true, 126), (32, true, 88), (33, true, 110), (34, true, 88), (35, true, 110), (36, true, 198), (37, true, 126), (39, true, 108), (40, true, 18), (41, true, 54), (43, true, 72), (44, true, 126), (46, true, 22), (47, true, 132), (48, true, 220), (49, true, 22), (50, true, 54), (51, true, 72), (52, true, 154), (53, true, 22), (54, true, 220), (55, true, 22), (56, true, 220), (57, true, 396), (58, true, 198), (59, true, 126), (60, true, 126), (61, true, 18), (62, true, 108), (63, true, 126), (64, true, 126), (65, true, 27), (66, true, 72), (67, true, 198), (68, true, 198), (69, true, 198), (70, true, 198), (71, true, 198), (73, true, 198), (74, false, 396), (75, false, 1062), (76, true, 198), (77, true, 198), (78, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse208_subset r hr


end ProofLab.Erdos1011N41
