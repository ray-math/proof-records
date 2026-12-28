import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse345

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf690 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse345)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 144), (9, true, 54), (10, true, 90), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 108), (15, true, 36), (16, true, 144), (17, true, 54), (18, true, 90), (20, true, 54), (21, true, 36), (22, true, 54), (23, true, 1242), (25, true, 144), (27, true, 198), (28, true, 198), (29, true, 198), (31, true, 144), (33, true, 144), (36, true, 144), (38, true, 54), (39, true, 90), (40, true, 198), (41, true, 198), (42, true, 198), (43, true, 144), (46, true, 144), (47, true, 144), (49, true, 144), (50, true, 22), (51, true, 22), (52, true, 220), (53, true, 110), (54, true, 22), (55, true, 144), (57, true, 22), (58, true, 220), (59, true, 22), (60, true, 110), (61, true, 22), (62, true, 22), (63, true, 220), (64, true, 396), (65, true, 198), (66, true, 144), (68, true, 144), (70, true, 144), (72, true, 144), (73, true, 108), (74, true, 36), (75, true, 45), (76, true, 54), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (86, true, 198), (89, false, 1188), (91, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse345_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf691 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse345)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 18), (8, true, 30), (9, true, 18), (10, true, 30), (11, true, 126), (12, true, 126), (13, true, 126), (14, true, 48), (16, true, 48), (18, true, 6), (19, true, 42), (20, true, 48), (24, true, 126), (26, true, 48), (27, true, 126), (28, true, 126), (29, true, 126), (30, true, 48), (32, true, 18), (34, true, 30), (35, true, 42), (37, true, 6), (39, true, 48), (40, true, 126), (41, true, 126), (42, true, 126), (44, true, 48), (45, true, 48), (48, true, 48), (49, true, 48), (50, true, 14), (51, true, 14), (52, true, 140), (53, true, 70), (54, true, 14), (56, true, 48), (57, true, 14), (58, true, 140), (59, true, 14), (60, true, 70), (61, true, 14), (62, true, 14), (63, true, 140), (64, true, 252), (65, true, 126), (67, true, 48), (68, true, 48), (69, true, 12), (71, true, 36), (72, true, 48), (73, true, 24), (74, true, 24), (76, true, 48), (77, true, 15), (78, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (86, true, 126), (89, false, 756), (91, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse345_subset r hr


end ProofLab.Erdos1011N41
