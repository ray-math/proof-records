import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse291

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf582 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse291)
    (cert := [(0, true, 27), (1, true, 60), (2, true, 21), (3, true, 33), (4, true, 27), (5, true, 15), (6, true, 60), (7, true, 33), (9, true, 39), (10, true, 60), (11, true, 21), (12, true, 60), (13, true, 60), (14, true, 60), (16, true, 54), (17, true, 50), (18, true, 6), (20, true, 6), (21, true, 50), (22, true, 60), (24, true, 30), (25, true, 60), (26, true, 20), (27, true, 10), (28, true, 60), (29, true, 40), (31, true, 6), (35, true, 6), (37, true, 6), (39, true, 6), (42, true, 6), (43, true, 10), (44, true, 60), (45, true, 40), (46, true, 30), (47, true, 60), (48, true, 20), (49, true, 50), (50, true, 60), (51, true, 6), (54, true, 6), (56, true, 6), (58, true, 6), (60, true, 110), (62, true, 110), (64, true, 110), (66, true, 6), (68, true, 6), (70, true, 6), (73, true, 6), (78, true, 220), (79, true, 6), (85, true, 220), (88, true, 110), (90, true, 220), (92, true, 110), (93, true, 6), (95, true, 6), (99, true, 6), (101, true, 6), (104, true, 6), (106, true, 6), (107, true, 49), (109, true, 24), (110, true, 60), (112, true, 60), (113, true, 60), (114, true, 60), (115, true, 60), (118, true, 60), (123, false, 1324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse291_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf583 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse291)
    (cert := [(2, true, 198), (3, true, 198), (8, true, 198), (10, true, 198), (13, true, 198), (15, true, 198), (18, true, 144), (19, true, 18), (20, true, 126), (23, true, 198), (24, true, 198), (27, true, 198), (30, true, 108), (32, true, 36), (33, true, 54), (34, true, 90), (36, true, 144), (38, true, 144), (40, true, 1242), (41, true, 144), (44, true, 198), (47, true, 198), (50, true, 198), (52, true, 144), (53, true, 144), (55, true, 144), (57, true, 144), (59, true, 198), (61, true, 198), (63, true, 198), (65, true, 144), (67, true, 144), (69, true, 144), (71, true, 72), (72, true, 72), (74, true, 220), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 110), (80, true, 144), (81, true, 22), (82, true, 22), (83, true, 22), (84, true, 220), (85, true, 110), (86, true, 22), (87, true, 220), (89, true, 396), (91, true, 198), (94, true, 144), (95, true, 54), (96, true, 54), (97, true, 36), (98, true, 144), (100, true, 144), (102, true, 90), (103, true, 54), (105, true, 45), (106, true, 54), (108, true, 198), (111, true, 198), (112, true, 198), (113, true, 198), (114, true, 198), (115, true, 198), (118, true, 198), (119, true, 198), (122, true, 198), (124, false, 990), (126, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse291_subset r hr


end ProofLab.Erdos1011N41
