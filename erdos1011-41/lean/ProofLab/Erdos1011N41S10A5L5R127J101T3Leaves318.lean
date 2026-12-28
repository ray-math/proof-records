import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse318

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf636 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse318)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 162), (11, true, 36), (12, true, 126), (15, true, 198), (16, true, 198), (18, true, 198), (20, true, 72), (21, true, 36), (22, true, 54), (23, true, 162), (25, true, 36), (26, true, 126), (28, true, 72), (30, true, 18), (31, true, 72), (32, true, 1422), (34, true, 162), (36, true, 198), (40, true, 198), (41, true, 198), (42, true, 162), (45, true, 162), (47, true, 162), (50, true, 162), (52, true, 198), (53, true, 198), (54, true, 198), (55, true, 162), (57, true, 162), (60, true, 162), (62, true, 162), (64, true, 22), (65, true, 22), (66, true, 220), (67, true, 110), (68, true, 22), (70, true, 162), (71, true, 22), (72, true, 220), (73, true, 22), (74, true, 110), (75, true, 22), (76, true, 22), (77, true, 220), (78, true, 396), (79, true, 198), (81, true, 162), (82, true, 126), (83, true, 36), (85, true, 162), (87, true, 126), (88, true, 36), (90, true, 162), (91, true, 63), (92, true, 36), (94, true, 198), (95, true, 198), (96, true, 198), (99, true, 198), (100, true, 198), (101, true, 198), (105, true, 198), (108, false, 990), (109, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse318_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf637 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse318)
    (cert := [(1, true, 126), (2, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (9, true, 48), (10, true, 126), (13, true, 48), (14, true, 112), (15, true, 14), (17, true, 126), (18, true, 126), (19, true, 48), (24, true, 48), (25, true, 30), (26, true, 12), (27, true, 6), (29, true, 24), (31, true, 24), (33, true, 126), (35, true, 48), (37, true, 126), (38, true, 112), (39, true, 14), (41, true, 126), (43, true, 30), (44, true, 18), (46, true, 48), (48, true, 48), (49, true, 48), (51, true, 126), (53, true, 126), (54, true, 126), (56, true, 48), (58, true, 48), (59, true, 30), (61, true, 18), (63, true, 48), (64, true, 28), (66, true, 14), (67, true, 70), (68, true, 140), (69, true, 48), (71, true, 28), (72, true, 14), (74, true, 70), (75, true, 140), (76, true, 14), (77, true, 140), (78, true, 252), (79, true, 126), (80, true, 48), (82, true, 48), (84, true, 48), (86, true, 30), (88, true, 18), (89, true, 36), (90, true, 12), (92, true, 48), (93, true, 15), (94, true, 126), (95, true, 126), (96, true, 126), (97, true, 126), (98, true, 126), (99, true, 126), (100, true, 126), (101, true, 126), (105, true, 126), (108, false, 630), (109, true, 126), (110, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse318_subset r hr


end ProofLab.Erdos1011N41
