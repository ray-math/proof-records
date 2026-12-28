import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse98

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf196 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse98)
    (cert := [(2, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (10, true, 198), (14, true, 36), (16, true, 72), (17, true, 108), (21, true, 198), (22, true, 132), (24, true, 66), (25, true, 198), (28, true, 108), (30, true, 18), (31, true, 90), (32, true, 36), (34, true, 72), (36, true, 108), (37, true, 882), (39, true, 792), (40, true, 198), (41, true, 198), (42, true, 198), (43, true, 198), (44, true, 108), (46, true, 198), (48, true, 198), (49, true, 198), (50, true, 88), (51, true, 110), (53, true, 198), (55, true, 108), (57, true, 108), (60, true, 108), (63, true, 108), (65, true, 22), (66, true, 176), (67, true, 88), (68, true, 110), (71, true, 198), (72, true, 108), (74, true, 108), (76, true, 108), (78, true, 108), (80, true, 220), (81, true, 22), (82, true, 154), (85, true, 108), (86, true, 132), (87, true, 220), (88, true, 44), (89, true, 22), (90, true, 220), (92, true, 396), (95, true, 198), (98, true, 108), (100, true, 108), (102, true, 108), (104, true, 90), (105, true, 18), (106, true, 18), (107, true, 90), (109, true, 9), (110, true, 90), (112, true, 198), (113, true, 198), (114, true, 198), (116, true, 198), (117, true, 198), (118, false, 882), (121, false, 792), (123, true, 198), (124, true, 198), (125, true, 198), (126, true, 198), (127, true, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse98_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf197 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse98)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (11, true, 60), (12, true, 60), (13, true, 50), (15, true, 16), (18, true, 12), (19, true, 4), (20, true, 60), (21, true, 50), (22, true, 60), (23, true, 30), (24, true, 20), (25, true, 60), (26, true, 10), (27, true, 40), (29, true, 16), (31, true, 16), (33, true, 16), (35, true, 16), (37, true, 16), (38, true, 60), (44, true, 16), (45, true, 1290), (47, true, 110), (52, true, 110), (54, true, 110), (56, true, 16), (58, true, 12), (59, true, 4), (61, true, 16), (62, true, 16), (64, true, 10), (65, true, 60), (66, true, 40), (67, true, 30), (68, true, 60), (69, true, 20), (70, true, 50), (71, true, 60), (73, true, 16), (75, true, 16), (77, true, 16), (79, true, 16), (83, true, 220), (84, true, 16), (87, true, 220), (91, true, 110), (93, true, 220), (94, true, 60), (96, true, 50), (97, true, 4), (99, true, 12), (100, true, 16), (101, true, 8), (103, true, 8), (104, true, 16), (108, true, 16), (110, true, 16), (111, true, 39), (114, true, 60), (115, true, 60), (116, true, 60), (117, true, 60), (118, false, 16), (119, true, 60), (122, false, 1290)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse98_subset r hr


end ProofLab.Erdos1011N41
