import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse316

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf632 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1381, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1381, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse316)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 126), (8, true, 18), (9, true, 54), (10, true, 90), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 36), (15, true, 108), (16, true, 144), (17, true, 72), (18, true, 72), (19, true, 144), (20, true, 198), (21, true, 1242), (23, true, 144), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 144), (31, true, 144), (33, true, 144), (34, true, 144), (36, true, 198), (37, true, 198), (38, true, 198), (40, true, 144), (43, true, 144), (44, true, 108), (45, true, 36), (46, true, 144), (48, true, 22), (49, true, 22), (50, true, 220), (51, true, 110), (52, true, 22), (55, true, 144), (56, true, 22), (57, true, 220), (58, true, 22), (59, true, 110), (60, true, 22), (61, true, 22), (62, true, 220), (63, true, 396), (64, true, 198), (65, true, 54), (66, true, 90), (68, true, 144), (70, true, 126), (71, true, 18), (72, true, 144), (75, true, 144), (76, true, 45), (77, true, 54), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (88, false, 990), (91, true, 198), (92, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse316_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf633 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1381, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1381, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse316)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 48), (9, true, 12), (10, true, 36), (11, true, 126), (12, true, 126), (13, true, 126), (15, true, 48), (16, true, 48), (18, true, 48), (19, true, 48), (20, true, 126), (22, true, 126), (24, true, 48), (25, true, 126), (26, true, 126), (27, true, 126), (29, true, 48), (30, true, 48), (32, true, 30), (33, true, 18), (35, true, 48), (36, true, 126), (37, true, 126), (38, true, 126), (39, true, 24), (41, true, 24), (42, true, 48), (44, true, 6), (45, true, 42), (47, true, 48), (48, true, 14), (49, true, 14), (50, true, 140), (51, true, 70), (52, true, 14), (53, true, 30), (54, true, 18), (56, true, 14), (57, true, 140), (58, true, 14), (59, true, 70), (60, true, 14), (61, true, 14), (62, true, 140), (63, true, 252), (64, true, 126), (65, true, 48), (67, true, 48), (69, true, 18), (70, true, 30), (73, true, 48), (74, true, 12), (75, true, 36), (77, true, 48), (78, true, 15), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (85, true, 126), (88, false, 630), (91, true, 126), (92, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse316_subset r hr


end ProofLab.Erdos1011N41
