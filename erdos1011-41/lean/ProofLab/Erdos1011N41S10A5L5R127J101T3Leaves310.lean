import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse310

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf620 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse310)
    (cert := [(0, true, 50), (1, true, 50), (4, true, 34), (5, true, 50), (7, true, 11), (8, true, 6), (9, true, 50), (10, true, 50), (11, true, 39), (12, true, 50), (13, true, 10), (14, true, 50), (15, true, 40), (16, true, 10), (18, true, 11), (20, true, 11), (22, true, 50), (23, true, 10), (24, true, 40), (25, true, 20), (26, true, 60), (28, true, 11), (30, true, 10), (32, true, 1), (33, true, 11), (35, true, 5), (36, true, 6), (38, true, 439), (41, true, 11), (42, true, 60), (45, true, 50), (46, true, 10), (47, true, 60), (49, true, 11), (51, true, 11), (52, true, 11), (54, true, 11), (58, true, 60), (60, true, 10), (62, true, 50), (63, true, 10), (64, true, 50), (65, true, 11), (68, true, 11), (69, true, 5), (71, true, 6), (72, true, 11), (76, true, 120), (79, true, 11), (80, true, 50), (82, true, 30), (83, true, 40), (86, true, 60), (87, true, 120), (88, true, 60), (89, true, 7), (91, true, 4), (92, true, 11), (94, true, 11), (98, true, 11), (101, true, 11), (103, true, 11), (104, true, 19), (105, true, 50), (106, true, 50), (107, true, 50), (108, true, 39), (109, true, 50), (110, true, 50), (111, true, 50), (112, true, 50), (113, true, 40), (114, false, 250), (115, true, 50), (117, false, 439)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse310_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf621 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse310)
    (cert := [(2, true, 198), (3, true, 198), (6, true, 198), (12, true, 198), (13, true, 198), (14, true, 198), (17, true, 162), (19, true, 36), (21, true, 126), (22, true, 198), (24, true, 198), (26, true, 198), (27, true, 36), (28, true, 18), (29, true, 108), (31, true, 162), (34, true, 162), (35, true, 162), (37, true, 1422), (39, true, 198), (40, true, 162), (43, true, 198), (44, true, 66), (45, true, 132), (47, true, 198), (48, true, 162), (50, true, 162), (53, true, 162), (55, true, 126), (56, true, 36), (57, true, 88), (59, true, 110), (61, true, 88), (62, true, 110), (63, true, 198), (66, true, 162), (67, true, 162), (70, true, 162), (73, true, 162), (74, true, 22), (75, true, 132), (76, true, 220), (77, true, 22), (78, true, 162), (80, true, 154), (81, true, 22), (82, true, 220), (84, true, 22), (85, true, 220), (87, true, 396), (88, true, 198), (90, true, 162), (92, true, 90), (93, true, 72), (95, true, 162), (96, true, 18), (97, true, 72), (98, true, 36), (99, true, 36), (100, true, 162), (102, true, 63), (103, true, 36), (107, true, 198), (108, true, 198), (109, true, 198), (110, true, 198), (111, true, 198), (112, true, 198), (114, false, 792), (115, true, 198), (116, true, 198), (118, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse310_subset r hr


end ProofLab.Erdos1011N41
