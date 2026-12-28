import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse216

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf432 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse216)
    (cert := [(2, true, 1), (7, true, 2), (12, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (18, true, 2), (29, true, 16), (31, true, 2), (34, true, 2), (36, true, 2), (41, true, 1), (42, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (55, true, 4), (60, true, 4), (62, true, 1), (64, true, 3), (65, true, 4), (66, true, 2), (75, true, 1), (81, false, 2), (84, false, 8), (88, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse216_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf433 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse216)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (8, true, 126), (9, true, 36), (10, true, 54), (11, true, 108), (13, true, 198), (15, true, 132), (17, true, 66), (18, true, 198), (19, true, 144), (20, true, 18), (21, true, 144), (22, true, 18), (23, true, 72), (24, true, 90), (25, true, 162), (26, true, 198), (27, true, 1422), (28, true, 162), (30, true, 198), (32, true, 88), (33, true, 110), (35, true, 198), (37, true, 162), (38, true, 162), (39, true, 162), (40, true, 162), (42, true, 22), (43, true, 176), (44, true, 88), (45, true, 110), (47, true, 198), (48, true, 162), (49, true, 162), (50, true, 162), (51, true, 162), (52, true, 220), (53, true, 22), (54, true, 154), (56, true, 72), (57, true, 54), (58, true, 36), (59, true, 132), (60, true, 220), (61, true, 44), (62, true, 22), (63, true, 220), (65, true, 396), (66, true, 198), (67, true, 162), (68, true, 162), (69, true, 126), (70, true, 36), (71, true, 162), (72, true, 162), (73, true, 63), (74, true, 36), (76, true, 198), (77, true, 198), (78, true, 198), (79, true, 198), (80, true, 198), (82, true, 198), (83, true, 198), (84, false, 594), (85, true, 198), (89, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse216_subset r hr


end ProofLab.Erdos1011N41
