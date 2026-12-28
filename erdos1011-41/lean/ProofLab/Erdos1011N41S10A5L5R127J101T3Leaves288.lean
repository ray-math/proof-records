import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse288

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf576 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse288)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 18), (7, true, 30), (9, true, 48), (10, true, 112), (11, true, 14), (12, true, 126), (13, true, 126), (15, true, 48), (17, true, 18), (18, true, 30), (19, true, 24), (20, true, 24), (21, true, 48), (23, true, 126), (24, true, 126), (26, true, 48), (27, true, 126), (28, true, 112), (29, true, 14), (30, true, 126), (32, true, 48), (34, true, 48), (35, true, 18), (37, true, 30), (38, true, 48), (39, true, 126), (40, true, 126), (41, true, 126), (42, true, 18), (44, true, 30), (45, true, 48), (48, true, 48), (49, true, 48), (51, true, 28), (52, true, 14), (53, true, 70), (54, true, 140), (55, true, 48), (57, true, 28), (58, true, 14), (59, true, 70), (60, true, 140), (61, true, 14), (62, true, 140), (63, true, 252), (64, true, 126), (65, true, 48), (67, true, 42), (69, true, 6), (70, true, 36), (71, true, 12), (73, true, 48), (75, true, 48), (77, true, 48), (78, true, 15), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (86, true, 126), (87, true, 126), (88, true, 126), (91, false, 504), (92, false, 126), (94, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse288_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf577 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse288)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 36), (7, true, 108), (8, true, 108), (9, true, 36), (10, true, 176), (11, true, 22), (12, true, 198), (13, true, 198), (14, true, 90), (15, true, 54), (16, true, 126), (17, true, 18), (19, true, 72), (20, true, 72), (21, true, 144), (22, true, 1242), (24, true, 198), (25, true, 144), (27, true, 198), (28, true, 176), (29, true, 22), (30, true, 198), (31, true, 144), (33, true, 144), (36, true, 144), (38, true, 144), (39, true, 198), (40, true, 198), (41, true, 198), (43, true, 144), (46, true, 144), (47, true, 144), (50, true, 144), (51, true, 44), (52, true, 22), (53, true, 110), (54, true, 220), (56, true, 144), (57, true, 44), (58, true, 22), (59, true, 110), (60, true, 220), (61, true, 22), (62, true, 220), (63, true, 396), (64, true, 198), (66, true, 144), (68, true, 54), (69, true, 90), (72, true, 144), (73, true, 144), (74, true, 54), (75, true, 90), (76, true, 45), (77, true, 54), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (86, true, 198), (87, true, 198), (88, true, 198), (91, false, 792), (92, false, 198), (94, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse288_subset r hr


end ProofLab.Erdos1011N41
