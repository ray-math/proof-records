import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse278

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf556 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse278)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 48), (8, true, 6), (9, true, 42), (10, true, 126), (11, true, 14), (12, true, 112), (13, true, 126), (15, true, 48), (17, true, 48), (18, true, 48), (19, true, 48), (20, true, 126), (22, true, 126), (24, true, 48), (25, true, 126), (26, true, 126), (27, true, 126), (29, true, 48), (30, true, 48), (32, true, 30), (34, true, 18), (36, true, 30), (37, true, 18), (38, true, 84), (39, true, 42), (40, true, 126), (41, true, 126), (42, true, 48), (44, true, 48), (46, true, 24), (47, true, 24), (49, true, 48), (50, true, 14), (51, true, 140), (52, true, 56), (53, true, 28), (54, true, 14), (55, true, 30), (56, true, 18), (58, true, 14), (59, true, 140), (60, true, 98), (61, true, 14), (62, true, 140), (63, true, 252), (64, true, 126), (65, true, 48), (66, true, 18), (68, true, 30), (69, true, 48), (72, true, 12), (73, true, 36), (74, true, 48), (77, true, 48), (78, true, 15), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (85, true, 126), (86, true, 126), (91, false, 504), (92, true, 126), (95, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse278_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf557 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse278)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 144), (8, true, 18), (9, true, 126), (10, true, 198), (11, true, 22), (12, true, 176), (13, true, 198), (14, true, 18), (15, true, 54), (16, true, 72), (17, true, 144), (18, true, 144), (19, true, 144), (20, true, 198), (21, true, 1242), (23, true, 144), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 144), (31, true, 144), (32, true, 36), (33, true, 108), (35, true, 144), (38, true, 132), (39, true, 66), (40, true, 198), (41, true, 198), (43, true, 144), (45, true, 144), (46, true, 36), (47, true, 108), (48, true, 144), (50, true, 22), (51, true, 220), (52, true, 88), (53, true, 44), (54, true, 22), (57, true, 144), (58, true, 22), (59, true, 220), (60, true, 154), (61, true, 22), (62, true, 220), (63, true, 396), (64, true, 198), (65, true, 144), (67, true, 144), (69, true, 54), (70, true, 90), (71, true, 144), (74, true, 54), (75, true, 90), (76, true, 45), (77, true, 54), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 198), (83, true, 198), (85, true, 198), (86, true, 198), (91, false, 792), (92, true, 198), (95, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse278_subset r hr


end ProofLab.Erdos1011N41
