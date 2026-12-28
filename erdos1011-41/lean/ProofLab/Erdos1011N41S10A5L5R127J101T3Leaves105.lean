import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse105

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf210 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse105)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (14, true, 162), (19, true, 162), (20, true, 198), (22, true, 132), (23, true, 66), (25, true, 198), (30, true, 162), (33, true, 162), (35, true, 162), (36, true, 162), (38, true, 198), (44, true, 90), (45, true, 72), (46, true, 198), (48, true, 88), (49, true, 110), (50, true, 198), (53, true, 126), (55, true, 36), (59, true, 162), (62, true, 36), (63, true, 126), (65, true, 162), (67, true, 22), (68, true, 176), (70, true, 88), (71, true, 110), (72, true, 198), (76, true, 18), (78, true, 36), (79, true, 108), (82, true, 162), (84, true, 162), (85, true, 162), (87, true, 220), (88, true, 22), (89, true, 154), (91, true, 72), (92, true, 54), (94, true, 36), (95, true, 132), (96, true, 220), (97, true, 44), (98, true, 22), (99, true, 220), (101, true, 396), (103, true, 198), (105, true, 126), (107, true, 36), (109, true, 162), (112, true, 162), (113, true, 162), (114, true, 162), (116, true, 63), (117, true, 36), (118, true, 198), (119, true, 198), (120, true, 198), (121, true, 198), (122, false, 1422), (123, true, 198), (124, true, 198), (127, true, 198), (128, false, 594), (131, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse105_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf211 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse105)
    (cert := [(0, true, 54), (1, true, 57), (2, true, 57), (3, true, 57), (4, true, 57), (5, true, 57), (6, true, 57), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 51), (13, true, 9), (14, true, 57), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 117), (20, true, 114), (21, true, 3), (22, true, 114), (24, true, 57), (25, true, 57), (26, true, 3), (27, true, 3), (28, true, 51), (29, true, 18), (30, true, 48), (31, true, 3), (32, true, 3), (33, true, 117), (34, true, 3), (35, true, 117), (36, true, 117), (37, true, 789), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 117), (46, true, 114), (47, true, 3), (48, true, 19), (49, true, 95), (50, true, 114), (51, true, 3), (52, true, 3), (54, true, 117), (56, true, 3), (57, true, 3), (58, true, 117), (60, true, 3), (61, true, 117), (64, true, 9), (65, true, 54), (66, true, 54), (67, true, 19), (68, true, 95), (69, true, 3), (70, true, 76), (71, true, 38), (73, true, 114), (74, true, 3), (75, true, 3), (77, true, 117), (80, true, 3), (81, true, 3), (82, true, 117), (83, true, 3), (84, true, 117), (85, true, 117), (86, true, 3), (87, true, 76), (88, true, 19), (89, true, 133), (90, true, 3), (93, true, 117), (95, true, 57), (96, true, 133), (97, true, 38), (98, true, 76), (99, true, 133), (100, true, 57), (102, true, 228), (103, true, 114), (104, true, 3), (106, true, 117), (108, true, 9), (109, true, 57), (110, true, 51), (111, true, 3), (112, true, 117), (113, true, 117), (114, true, 117), (115, true, 3), (116, true, 54), (118, true, 57), (119, true, 57), (120, true, 57), (121, true, 57), (122, false, 1143), (123, true, 57), (124, true, 57), (125, false, 57), (129, false, 399), (131, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse105_subset r hr


end ProofLab.Erdos1011N41
