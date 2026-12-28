import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse319

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf638 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse319)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 54), (7, true, 90), (8, true, 36), (9, true, 108), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 18), (14, true, 126), (17, true, 144), (18, true, 144), (19, true, 144), (20, true, 198), (21, true, 1242), (23, true, 144), (25, true, 198), (26, true, 198), (27, true, 198), (30, true, 144), (32, true, 144), (34, true, 144), (36, true, 144), (37, true, 198), (38, true, 198), (39, true, 198), (40, true, 144), (43, true, 144), (45, true, 54), (46, true, 90), (47, true, 144), (50, true, 220), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 110), (56, true, 144), (57, true, 22), (58, true, 22), (59, true, 22), (60, true, 220), (61, true, 110), (62, true, 22), (63, true, 220), (64, true, 396), (65, true, 198), (66, true, 144), (67, true, 144), (69, true, 54), (70, true, 36), (71, true, 54), (73, true, 144), (74, true, 72), (75, true, 72), (76, true, 45), (77, true, 54), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (89, true, 198), (92, false, 990), (93, true, 198), (95, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse319_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf639 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse319)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (7, true, 48), (9, true, 48), (10, true, 126), (11, true, 126), (12, true, 126), (14, true, 48), (15, true, 12), (16, true, 6), (17, true, 30), (18, true, 48), (19, true, 48), (20, true, 126), (22, true, 126), (24, true, 48), (25, true, 126), (26, true, 126), (27, true, 126), (28, true, 18), (29, true, 30), (31, true, 48), (33, true, 12), (34, true, 36), (35, true, 48), (37, true, 126), (38, true, 126), (39, true, 126), (41, true, 48), (42, true, 24), (44, true, 24), (45, true, 48), (48, true, 30), (49, true, 18), (50, true, 140), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 70), (55, true, 48), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 140), (61, true, 70), (62, true, 14), (63, true, 140), (64, true, 252), (65, true, 126), (66, true, 48), (68, true, 48), (70, true, 48), (72, true, 48), (74, true, 30), (75, true, 18), (77, true, 48), (78, true, 15), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (85, true, 126), (89, true, 126), (92, false, 630), (93, true, 126), (95, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse319_subset r hr


end ProofLab.Erdos1011N41
