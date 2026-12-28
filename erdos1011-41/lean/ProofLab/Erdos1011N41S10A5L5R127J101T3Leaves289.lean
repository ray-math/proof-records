import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse289

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf578 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse289)
    (cert := [(1, true, 126), (2, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (8, true, 126), (10, true, 18), (11, true, 30), (14, true, 48), (15, true, 112), (16, true, 14), (18, true, 126), (19, true, 126), (20, true, 48), (23, true, 18), (24, true, 30), (25, true, 24), (26, true, 24), (28, true, 48), (31, true, 126), (32, true, 126), (34, true, 48), (36, true, 126), (37, true, 112), (38, true, 14), (40, true, 126), (42, true, 48), (44, true, 48), (45, true, 18), (47, true, 30), (48, true, 48), (51, true, 126), (53, true, 126), (54, true, 126), (55, true, 18), (57, true, 30), (58, true, 48), (61, true, 48), (63, true, 48), (64, true, 28), (66, true, 14), (67, true, 70), (68, true, 140), (69, true, 48), (71, true, 28), (72, true, 14), (74, true, 70), (75, true, 140), (76, true, 14), (77, true, 140), (78, true, 252), (79, true, 126), (80, true, 48), (82, true, 42), (83, true, 6), (85, true, 36), (86, true, 12), (88, true, 48), (90, true, 48), (93, true, 48), (94, true, 15), (95, true, 126), (96, true, 126), (97, true, 126), (98, true, 126), (99, true, 126), (100, true, 126), (102, true, 126), (103, true, 126), (104, true, 126), (107, false, 504), (108, false, 126), (110, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse289_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf579 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse289)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (9, true, 162), (12, true, 36), (13, true, 126), (16, true, 198), (17, true, 198), (19, true, 198), (20, true, 72), (21, true, 90), (22, true, 162), (25, true, 36), (26, true, 108), (27, true, 18), (28, true, 144), (29, true, 18), (30, true, 1422), (33, true, 162), (35, true, 198), (39, true, 198), (40, true, 198), (41, true, 162), (43, true, 162), (46, true, 162), (48, true, 36), (49, true, 90), (50, true, 36), (52, true, 198), (53, true, 198), (54, true, 198), (56, true, 162), (59, true, 162), (60, true, 162), (62, true, 162), (64, true, 22), (65, true, 22), (66, true, 220), (67, true, 110), (68, true, 22), (70, true, 162), (71, true, 22), (72, true, 220), (73, true, 22), (74, true, 110), (75, true, 22), (76, true, 22), (77, true, 220), (78, true, 396), (79, true, 198), (81, true, 162), (82, true, 54), (84, true, 108), (87, true, 162), (89, true, 162), (91, true, 162), (92, true, 63), (93, true, 36), (95, true, 198), (96, true, 198), (97, true, 198), (99, true, 198), (100, true, 198), (102, true, 198), (103, true, 198), (107, false, 792), (109, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse289_subset r hr


end ProofLab.Erdos1011N41
