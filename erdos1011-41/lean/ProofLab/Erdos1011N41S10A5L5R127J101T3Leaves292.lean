import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse292

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf584 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse292)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 42), (7, true, 6), (9, true, 48), (10, true, 126), (11, true, 126), (12, true, 126), (14, true, 48), (16, true, 48), (17, true, 18), (18, true, 30), (19, true, 48), (21, true, 126), (23, true, 48), (24, true, 126), (25, true, 126), (26, true, 126), (27, true, 48), (29, true, 48), (32, true, 48), (33, true, 18), (34, true, 30), (35, true, 126), (36, true, 126), (37, true, 126), (39, true, 30), (40, true, 18), (42, true, 48), (44, true, 48), (45, true, 48), (47, true, 140), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 70), (52, true, 48), (54, true, 14), (55, true, 14), (56, true, 14), (57, true, 140), (58, true, 70), (59, true, 14), (60, true, 140), (61, true, 252), (62, true, 126), (64, true, 48), (65, true, 18), (66, true, 30), (69, true, 12), (71, true, 36), (72, true, 48), (73, true, 12), (74, true, 36), (76, true, 48), (77, true, 15), (78, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (86, true, 126), (87, true, 126), (90, true, 126), (92, false, 630), (94, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse292_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf585 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse292)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 144), (8, true, 18), (9, true, 126), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 108), (14, true, 36), (15, true, 54), (16, true, 90), (17, true, 144), (19, true, 144), (20, true, 1242), (22, true, 144), (24, true, 198), (25, true, 198), (26, true, 198), (28, true, 144), (30, true, 144), (31, true, 144), (34, true, 144), (35, true, 198), (36, true, 198), (37, true, 198), (38, true, 144), (41, true, 144), (43, true, 144), (45, true, 72), (46, true, 72), (47, true, 220), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 110), (53, true, 144), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 220), (58, true, 110), (59, true, 22), (60, true, 220), (61, true, 396), (62, true, 198), (63, true, 144), (65, true, 54), (67, true, 54), (68, true, 36), (70, true, 144), (72, true, 144), (73, true, 90), (74, true, 54), (75, true, 45), (76, true, 54), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (86, true, 198), (87, true, 198), (90, true, 198), (92, false, 990), (94, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse292_subset r hr


end ProofLab.Erdos1011N41
