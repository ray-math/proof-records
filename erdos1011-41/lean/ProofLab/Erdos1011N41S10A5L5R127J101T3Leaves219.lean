import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse219

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf438 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse219)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 108), (7, true, 36), (8, true, 144), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 90), (13, true, 54), (15, true, 144), (16, true, 72), (17, true, 72), (18, true, 144), (19, true, 1242), (21, true, 144), (23, true, 198), (24, true, 198), (25, true, 198), (26, true, 144), (28, true, 144), (31, true, 126), (32, true, 18), (34, true, 144), (37, true, 198), (38, true, 198), (39, true, 66), (40, true, 132), (41, true, 110), (42, true, 88), (43, true, 198), (44, true, 144), (47, true, 144), (48, true, 36), (49, true, 54), (50, true, 54), (52, true, 144), (53, true, 220), (54, true, 154), (55, true, 22), (58, true, 144), (59, true, 22), (60, true, 110), (61, true, 22), (62, true, 22), (63, true, 220), (64, true, 22), (65, true, 220), (66, true, 396), (67, true, 198), (68, true, 144), (69, true, 144), (71, true, 144), (72, true, 144), (74, true, 126), (75, true, 18), (76, true, 45), (77, true, 54), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (85, true, 198), (86, true, 198), (87, false, 594), (90, true, 396), (91, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse219_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf439 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse219)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 48), (8, true, 48), (9, true, 126), (10, true, 126), (11, true, 126), (12, true, 48), (14, true, 18), (15, true, 30), (16, true, 36), (17, true, 12), (18, true, 48), (20, true, 126), (22, true, 48), (23, true, 126), (24, true, 126), (25, true, 126), (27, true, 48), (29, true, 18), (30, true, 30), (31, true, 48), (33, true, 6), (35, true, 30), (36, true, 12), (37, true, 126), (38, true, 126), (39, true, 42), (40, true, 84), (41, true, 70), (42, true, 56), (43, true, 126), (45, true, 48), (46, true, 48), (50, true, 48), (51, true, 48), (53, true, 140), (54, true, 98), (55, true, 14), (56, true, 24), (57, true, 24), (59, true, 14), (60, true, 70), (61, true, 14), (62, true, 14), (63, true, 140), (64, true, 14), (65, true, 140), (66, true, 252), (67, true, 126), (68, true, 48), (70, true, 48), (71, true, 48), (73, true, 48), (74, true, 18), (75, true, 30), (77, true, 48), (78, true, 15), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (85, true, 126), (86, true, 126), (87, false, 378), (90, true, 252), (91, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse219_subset r hr


end ProofLab.Erdos1011N41
