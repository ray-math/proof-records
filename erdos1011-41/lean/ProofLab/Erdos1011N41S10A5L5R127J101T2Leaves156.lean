import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse156

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf312 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse156)
    (cert := [(4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (11, true, 198), (16, true, 36), (17, true, 72), (18, true, 36), (19, true, 72), (22, true, 198), (24, true, 132), (26, true, 66), (27, true, 198), (30, true, 54), (31, true, 54), (33, true, 108), (36, true, 108), (38, true, 108), (42, true, 882), (43, true, 792), (44, true, 198), (45, true, 198), (46, true, 198), (47, true, 198), (48, true, 108), (50, true, 198), (51, true, 198), (52, true, 198), (53, true, 88), (54, true, 110), (56, true, 198), (58, true, 108), (60, true, 108), (62, true, 90), (63, true, 18), (65, true, 108), (68, true, 22), (69, true, 176), (70, true, 88), (71, true, 110), (74, true, 198), (75, true, 108), (76, true, 108), (77, true, 108), (79, true, 108), (80, true, 220), (81, true, 22), (82, true, 154), (84, true, 108), (86, true, 132), (87, true, 220), (88, true, 44), (89, true, 22), (90, true, 220), (92, true, 396), (95, true, 198), (97, true, 90), (98, true, 18), (100, true, 108), (102, true, 108), (104, true, 108), (106, true, 108), (108, true, 9), (109, true, 90), (111, true, 198), (112, true, 198), (113, true, 198), (115, true, 198), (116, true, 198), (119, false, 882), (120, false, 792), (122, true, 198), (123, true, 198), (124, true, 198), (125, true, 198), (126, true, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse156_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf313 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse156)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (7, true, 84), (8, true, 84), (9, true, 84), (10, true, 84), (12, true, 84), (13, true, 84), (14, true, 70), (15, true, 60), (19, true, 36), (20, true, 24), (21, true, 84), (22, true, 42), (23, true, 28), (24, true, 84), (25, true, 70), (27, true, 84), (28, true, 14), (29, true, 56), (31, true, 60), (32, true, 60), (34, true, 24), (35, true, 24), (37, true, 12), (39, true, 24), (40, true, 36), (41, true, 84), (42, true, 240), (48, true, 60), (49, true, 2224), (55, true, 154), (57, true, 154), (59, true, 60), (61, true, 60), (64, true, 60), (66, true, 60), (67, true, 42), (68, true, 84), (69, true, 28), (70, true, 14), (71, true, 84), (72, true, 56), (73, true, 70), (74, true, 84), (75, true, 60), (76, true, 60), (78, true, 60), (79, true, 60), (83, true, 308), (85, true, 60), (87, true, 308), (91, true, 154), (93, true, 308), (94, true, 84), (96, true, 70), (99, true, 60), (101, true, 60), (103, true, 60), (105, true, 60), (107, true, 60), (109, true, 60), (110, true, 17), (113, true, 84), (114, true, 84), (115, true, 84), (116, true, 84), (117, true, 84), (119, false, 240), (121, false, 154), (124, false, 2224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse156_subset r hr


end ProofLab.Erdos1011N41
