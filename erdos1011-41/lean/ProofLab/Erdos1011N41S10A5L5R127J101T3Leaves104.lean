import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse104

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf208 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse104)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (14, true, 162), (19, true, 162), (20, true, 198), (22, true, 132), (23, true, 66), (24, true, 198), (29, true, 162), (32, true, 162), (34, true, 162), (35, true, 162), (37, true, 198), (43, true, 90), (44, true, 72), (45, true, 198), (47, true, 88), (48, true, 110), (50, true, 198), (53, true, 126), (55, true, 36), (59, true, 162), (62, true, 36), (63, true, 126), (65, true, 162), (67, true, 22), (68, true, 176), (70, true, 88), (71, true, 110), (72, true, 198), (75, true, 18), (77, true, 36), (78, true, 108), (81, true, 162), (83, true, 162), (84, true, 162), (86, true, 220), (87, true, 22), (88, true, 154), (90, true, 72), (91, true, 54), (93, true, 36), (94, true, 132), (95, true, 220), (96, true, 44), (97, true, 22), (98, true, 220), (100, true, 396), (101, true, 198), (103, true, 126), (105, true, 36), (107, true, 162), (110, true, 162), (111, true, 162), (112, true, 162), (114, true, 63), (115, true, 36), (116, true, 198), (117, true, 198), (118, true, 198), (119, true, 198), (120, false, 1422), (121, true, 198), (122, true, 198), (125, true, 198), (126, false, 594), (129, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse104_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf209 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse104)
    (cert := [(0, true, 54), (1, true, 57), (2, true, 57), (3, true, 57), (4, true, 57), (5, true, 57), (6, true, 57), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 51), (13, true, 9), (14, true, 57), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 117), (20, true, 114), (21, true, 3), (22, true, 114), (24, true, 114), (25, true, 3), (26, true, 3), (27, true, 51), (28, true, 18), (29, true, 48), (30, true, 3), (31, true, 3), (32, true, 117), (33, true, 3), (34, true, 117), (35, true, 117), (36, true, 789), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 117), (45, true, 114), (46, true, 3), (47, true, 19), (48, true, 95), (49, true, 57), (50, true, 57), (51, true, 3), (52, true, 3), (54, true, 117), (56, true, 3), (57, true, 3), (58, true, 117), (60, true, 3), (61, true, 117), (64, true, 9), (65, true, 54), (66, true, 54), (67, true, 19), (68, true, 95), (69, true, 3), (70, true, 76), (71, true, 38), (72, true, 114), (73, true, 3), (74, true, 3), (76, true, 117), (79, true, 3), (80, true, 3), (81, true, 117), (82, true, 3), (83, true, 117), (84, true, 117), (85, true, 3), (86, true, 76), (87, true, 19), (88, true, 133), (89, true, 3), (92, true, 117), (94, true, 57), (95, true, 133), (96, true, 38), (97, true, 76), (98, true, 133), (99, true, 57), (100, true, 228), (101, true, 114), (102, true, 3), (104, true, 117), (106, true, 9), (107, true, 57), (108, true, 51), (109, true, 3), (110, true, 117), (111, true, 117), (112, true, 117), (113, true, 3), (114, true, 54), (116, true, 57), (117, true, 57), (118, true, 57), (119, true, 57), (120, false, 1143), (121, true, 57), (122, true, 57), (123, false, 57), (126, false, 399), (129, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse104_subset r hr


end ProofLab.Erdos1011N41
