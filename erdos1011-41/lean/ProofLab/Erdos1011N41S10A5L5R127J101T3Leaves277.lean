import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse277

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf554 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse277)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 162), (9, true, 36), (10, true, 126), (12, true, 198), (13, true, 198), (15, true, 198), (19, true, 72), (20, true, 90), (21, true, 162), (23, true, 36), (25, true, 108), (26, true, 18), (27, true, 144), (29, true, 18), (30, true, 1422), (33, true, 162), (35, true, 198), (38, true, 198), (39, true, 198), (40, true, 162), (42, true, 162), (45, true, 162), (47, true, 36), (48, true, 90), (49, true, 36), (51, true, 198), (53, true, 198), (54, true, 198), (55, true, 162), (57, true, 162), (60, true, 162), (62, true, 162), (63, true, 22), (64, true, 22), (65, true, 220), (66, true, 110), (68, true, 22), (69, true, 162), (71, true, 22), (72, true, 220), (73, true, 22), (74, true, 110), (75, true, 22), (77, true, 22), (78, true, 220), (79, true, 396), (80, true, 198), (82, true, 162), (83, true, 54), (85, true, 108), (86, true, 162), (90, true, 162), (93, true, 162), (94, true, 63), (95, true, 36), (96, true, 198), (97, true, 198), (98, true, 198), (99, true, 198), (100, true, 198), (103, true, 198), (105, true, 198), (108, false, 792), (109, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse277_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf555 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse277)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (8, true, 144), (9, true, 18), (10, true, 126), (11, true, 198), (13, true, 22), (14, true, 176), (16, true, 198), (17, true, 18), (18, true, 54), (19, true, 72), (22, true, 144), (24, true, 144), (28, true, 144), (31, true, 198), (32, true, 1242), (34, true, 144), (36, true, 198), (37, true, 198), (39, true, 198), (41, true, 144), (43, true, 144), (44, true, 36), (46, true, 108), (47, true, 144), (50, true, 132), (51, true, 66), (52, true, 198), (54, true, 198), (56, true, 144), (58, true, 144), (59, true, 36), (61, true, 108), (62, true, 144), (63, true, 22), (64, true, 220), (65, true, 88), (66, true, 44), (67, true, 22), (70, true, 144), (72, true, 22), (73, true, 220), (76, true, 154), (77, true, 22), (78, true, 220), (79, true, 396), (80, true, 198), (81, true, 144), (84, true, 144), (87, true, 54), (88, true, 90), (89, true, 144), (91, true, 54), (92, true, 90), (94, true, 45), (95, true, 54), (96, true, 198), (97, true, 198), (98, true, 198), (99, true, 198), (100, true, 198), (102, true, 198), (103, true, 198), (108, false, 792), (109, true, 198), (112, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse277_subset r hr


end ProofLab.Erdos1011N41
