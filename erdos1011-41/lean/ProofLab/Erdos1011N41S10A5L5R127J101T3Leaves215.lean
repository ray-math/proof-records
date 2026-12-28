import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse215

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf430 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse215)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 144), (8, true, 36), (9, true, 108), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 36), (14, true, 54), (15, true, 54), (17, true, 144), (18, true, 108), (19, true, 36), (20, true, 144), (21, true, 198), (22, true, 1242), (24, true, 144), (26, true, 198), (27, true, 198), (28, true, 198), (30, true, 144), (32, true, 144), (34, true, 90), (35, true, 54), (36, true, 144), (39, true, 66), (40, true, 132), (41, true, 110), (42, true, 88), (43, true, 198), (45, true, 144), (47, true, 144), (48, true, 90), (50, true, 54), (53, true, 144), (54, true, 220), (55, true, 154), (56, true, 22), (58, true, 144), (59, true, 22), (60, true, 110), (61, true, 22), (62, true, 22), (63, true, 220), (64, true, 22), (65, true, 220), (66, true, 396), (67, true, 198), (69, true, 144), (70, true, 144), (72, true, 144), (73, true, 144), (75, true, 90), (76, true, 54), (77, true, 45), (78, true, 54), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (87, true, 198), (88, true, 198), (89, false, 594), (90, true, 198), (92, false, 198), (93, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse215_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf431 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse215)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 48), (9, true, 48), (10, true, 126), (11, true, 126), (12, true, 126), (13, true, 18), (14, true, 30), (16, true, 18), (17, true, 30), (18, true, 42), (19, true, 6), (20, true, 48), (21, true, 126), (23, true, 126), (25, true, 48), (26, true, 126), (27, true, 126), (28, true, 126), (29, true, 18), (31, true, 30), (33, true, 48), (34, true, 48), (37, true, 30), (38, true, 18), (39, true, 42), (40, true, 84), (41, true, 70), (42, true, 56), (43, true, 126), (44, true, 48), (46, true, 48), (48, true, 6), (49, true, 30), (51, true, 12), (52, true, 48), (54, true, 140), (55, true, 98), (56, true, 14), (57, true, 48), (59, true, 14), (60, true, 70), (61, true, 14), (62, true, 14), (63, true, 140), (64, true, 14), (65, true, 140), (66, true, 252), (67, true, 126), (68, true, 48), (71, true, 48), (72, true, 48), (74, true, 48), (75, true, 48), (78, true, 48), (79, true, 15), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (85, true, 126), (87, true, 126), (88, true, 126), (89, false, 378), (90, true, 126), (92, false, 126), (93, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse215_subset r hr


end ProofLab.Erdos1011N41
