import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse287

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf574 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse287)
    (cert := [(0, true, 33), (1, true, 60), (2, true, 51), (3, true, 60), (5, true, 27), (6, true, 9), (7, true, 60), (8, true, 9), (9, true, 60), (10, true, 27), (11, true, 54), (12, true, 60), (13, true, 60), (15, true, 60), (16, true, 50), (17, true, 6), (20, true, 6), (21, true, 60), (22, true, 30), (23, true, 20), (24, true, 60), (25, true, 50), (26, true, 60), (27, true, 10), (28, true, 40), (31, true, 6), (33, true, 6), (36, true, 6), (38, true, 6), (42, true, 6), (44, true, 110), (47, true, 110), (49, true, 110), (51, true, 6), (53, true, 6), (55, true, 6), (57, true, 6), (58, true, 30), (59, true, 60), (60, true, 20), (61, true, 10), (62, true, 60), (63, true, 40), (64, true, 50), (65, true, 60), (67, true, 6), (68, true, 6), (71, true, 6), (72, true, 6), (76, true, 220), (78, true, 6), (83, true, 220), (86, true, 110), (88, true, 220), (90, true, 110), (92, true, 6), (95, true, 6), (96, true, 6), (98, true, 6), (99, true, 6), (102, true, 6), (103, true, 49), (105, true, 24), (106, true, 60), (107, true, 60), (108, true, 60), (109, true, 60), (110, true, 60), (113, true, 60), (116, false, 1324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse287_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf575 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse287)
    (cert := [(3, true, 198), (4, true, 198), (8, true, 198), (9, true, 198), (12, true, 198), (14, true, 198), (17, true, 36), (18, true, 108), (19, true, 108), (20, true, 36), (21, true, 176), (22, true, 22), (25, true, 198), (27, true, 198), (29, true, 90), (30, true, 54), (32, true, 126), (34, true, 18), (35, true, 72), (36, true, 72), (37, true, 144), (39, true, 1242), (40, true, 198), (41, true, 144), (43, true, 198), (45, true, 176), (46, true, 22), (48, true, 198), (50, true, 144), (52, true, 144), (54, true, 144), (56, true, 144), (58, true, 198), (62, true, 198), (64, true, 198), (66, true, 144), (69, true, 144), (70, true, 144), (72, true, 144), (73, true, 44), (74, true, 22), (75, true, 110), (77, true, 220), (79, true, 144), (80, true, 44), (81, true, 22), (82, true, 110), (83, true, 220), (84, true, 22), (85, true, 220), (87, true, 396), (89, true, 198), (91, true, 144), (93, true, 54), (94, true, 90), (97, true, 144), (98, true, 144), (99, true, 54), (100, true, 90), (101, true, 45), (102, true, 54), (104, true, 198), (106, true, 198), (107, true, 198), (108, true, 198), (109, true, 198), (110, true, 198), (112, true, 198), (113, true, 198), (114, true, 198), (117, false, 792), (118, false, 198), (120, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse287_subset r hr


end ProofLab.Erdos1011N41
