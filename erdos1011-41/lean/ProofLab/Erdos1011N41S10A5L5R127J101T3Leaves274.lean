import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse274

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf548 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse274)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 162), (11, true, 36), (12, true, 126), (14, true, 198), (16, true, 198), (17, true, 198), (18, true, 72), (19, true, 90), (20, true, 162), (22, true, 36), (23, true, 108), (24, true, 18), (25, true, 144), (27, true, 18), (28, true, 1422), (31, true, 162), (33, true, 198), (36, true, 198), (37, true, 198), (38, true, 162), (40, true, 162), (42, true, 162), (44, true, 36), (45, true, 90), (46, true, 36), (48, true, 198), (50, true, 198), (51, true, 198), (52, true, 162), (54, true, 162), (56, true, 162), (58, true, 162), (59, true, 22), (60, true, 22), (61, true, 220), (62, true, 110), (63, true, 22), (64, true, 162), (66, true, 22), (67, true, 220), (68, true, 22), (69, true, 110), (70, true, 22), (72, true, 22), (73, true, 220), (74, true, 396), (75, true, 198), (77, true, 162), (79, true, 54), (81, true, 108), (83, true, 162), (87, true, 162), (89, true, 162), (90, true, 63), (91, true, 36), (92, true, 198), (93, true, 198), (94, true, 198), (96, true, 198), (97, true, 198), (99, true, 198), (100, true, 198), (102, false, 792), (106, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse274_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf549 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse274)
    (cert := [(1, true, 198), (2, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (9, true, 126), (10, true, 18), (12, true, 18), (13, true, 126), (15, true, 198), (16, true, 198), (17, true, 198), (18, true, 144), (20, true, 108), (21, true, 36), (22, true, 144), (25, true, 72), (26, true, 72), (29, true, 198), (30, true, 1242), (32, true, 144), (34, true, 198), (35, true, 198), (37, true, 198), (39, true, 144), (41, true, 144), (43, true, 144), (44, true, 144), (47, true, 198), (49, true, 198), (51, true, 198), (53, true, 144), (55, true, 144), (57, true, 144), (58, true, 144), (59, true, 220), (60, true, 22), (61, true, 22), (62, true, 22), (63, true, 110), (65, true, 144), (66, true, 22), (67, true, 22), (68, true, 22), (70, true, 220), (71, true, 110), (72, true, 22), (73, true, 220), (74, true, 396), (75, true, 198), (76, true, 90), (78, true, 54), (80, true, 144), (82, true, 54), (84, true, 36), (85, true, 54), (86, true, 144), (88, true, 144), (90, true, 45), (91, true, 54), (92, true, 198), (93, true, 198), (94, true, 198), (95, true, 198), (96, true, 198), (97, true, 198), (99, true, 198), (100, true, 198), (102, false, 792), (106, true, 198), (108, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse274_subset r hr


end ProofLab.Erdos1011N41
