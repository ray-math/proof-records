import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse290

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf580 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse290)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 144), (8, true, 54), (9, true, 90), (10, true, 176), (11, true, 22), (12, true, 198), (13, true, 198), (14, true, 144), (15, true, 36), (16, true, 54), (17, true, 54), (18, true, 36), (19, true, 108), (20, true, 144), (21, true, 198), (22, true, 1242), (24, true, 144), (26, true, 198), (27, true, 176), (28, true, 22), (29, true, 198), (31, true, 144), (32, true, 144), (34, true, 144), (35, true, 144), (37, true, 198), (38, true, 198), (39, true, 198), (41, true, 144), (43, true, 144), (45, true, 144), (46, true, 144), (49, true, 44), (50, true, 22), (51, true, 110), (52, true, 220), (54, true, 144), (55, true, 44), (56, true, 22), (57, true, 110), (58, true, 220), (59, true, 22), (60, true, 220), (61, true, 396), (62, true, 198), (63, true, 126), (64, true, 18), (65, true, 144), (68, true, 144), (70, true, 144), (71, true, 36), (72, true, 54), (73, true, 54), (74, true, 45), (75, true, 54), (77, true, 198), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (84, true, 198), (85, true, 198), (89, false, 792), (91, true, 198), (92, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse290_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf581 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse290)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 18), (7, true, 30), (9, true, 48), (10, true, 112), (11, true, 14), (12, true, 126), (13, true, 126), (14, true, 48), (15, true, 6), (16, true, 12), (17, true, 30), (18, true, 36), (19, true, 12), (20, true, 48), (21, true, 126), (23, true, 126), (25, true, 48), (26, true, 126), (27, true, 112), (28, true, 14), (29, true, 126), (30, true, 48), (33, true, 48), (34, true, 48), (36, true, 48), (37, true, 126), (38, true, 126), (39, true, 126), (40, true, 48), (42, true, 18), (44, true, 30), (45, true, 48), (47, true, 18), (48, true, 30), (49, true, 28), (50, true, 14), (51, true, 70), (52, true, 140), (53, true, 48), (55, true, 28), (56, true, 14), (57, true, 70), (58, true, 140), (59, true, 14), (60, true, 140), (61, true, 252), (62, true, 126), (63, true, 48), (66, true, 48), (67, true, 36), (68, true, 12), (69, true, 48), (72, true, 48), (75, true, 48), (76, true, 15), (77, true, 126), (78, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (84, true, 126), (85, true, 126), (89, false, 504), (91, true, 126), (92, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse290_subset r hr


end ProofLab.Erdos1011N41
