import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse145

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf290 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse145)
    (cert := [(0, true, 16), (1, true, 36), (2, true, 272), (3, true, 16), (6, true, 20), (7, true, 20), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 36), (12, true, 18), (13, true, 272), (14, true, 18), (17, true, 16), (18, true, 16), (20, true, 18), (21, true, 36), (22, true, 54), (24, true, 18), (25, true, 36), (27, true, 16), (29, true, 16), (32, true, 16), (34, true, 4), (36, true, 12), (39, true, 272), (40, true, 124), (41, true, 470), (42, true, 36), (46, true, 36), (47, true, 16), (48, true, 36), (49, true, 36), (50, true, 272), (51, true, 54), (53, true, 54), (55, true, 236), (56, true, 54), (57, true, 16), (58, true, 16), (60, true, 16), (61, true, 16), (62, true, 36), (63, true, 18), (64, true, 36), (65, true, 18), (66, true, 54), (67, true, 16), (68, true, 16), (69, true, 4), (70, true, 8), (71, true, 4), (72, true, 16), (73, true, 108), (75, true, 16), (76, true, 108), (77, true, 52), (78, true, 2), (79, true, 108), (80, true, 36), (81, true, 18), (82, true, 16), (83, true, 16), (84, true, 16), (86, true, 16), (88, true, 16), (91, true, 16), (92, true, 11), (93, true, 36), (94, true, 20), (95, true, 20), (96, true, 36), (97, true, 36), (98, true, 36), (100, true, 272), (101, false, 124), (102, false, 470), (103, false, 236), (105, true, 36), (106, true, 36), (107, true, 344)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse145_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf291 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse145)
    (cert := [(1, true, 132), (2, true, 572), (4, true, 132), (5, true, 132), (8, true, 132), (11, true, 132), (12, true, 66), (14, true, 66), (15, true, 60), (16, true, 48), (19, true, 108), (20, true, 198), (22, true, 66), (23, true, 132), (24, true, 66), (25, true, 132), (26, true, 24), (27, true, 84), (28, true, 84), (30, true, 24), (31, true, 72), (33, true, 36), (34, true, 48), (35, true, 24), (36, true, 24), (37, true, 12), (38, true, 132), (39, true, 572), (40, true, 948), (41, true, 858), (43, true, 132), (44, true, 572), (45, true, 132), (47, true, 108), (52, true, 198), (54, true, 198), (55, true, 440), (56, true, 198), (57, true, 108), (58, true, 108), (59, true, 108), (61, true, 108), (62, true, 132), (63, true, 66), (64, true, 132), (65, true, 66), (66, true, 198), (67, true, 108), (68, true, 108), (70, true, 108), (72, true, 108), (73, true, 220), (74, true, 176), (75, true, 108), (76, true, 396), (77, true, 154), (78, true, 44), (79, true, 396), (81, true, 198), (82, true, 108), (83, true, 108), (85, true, 108), (86, true, 108), (87, true, 84), (89, true, 24), (90, true, 9), (91, true, 90), (93, true, 132), (94, true, 132), (95, true, 132), (97, true, 132), (98, true, 132), (99, true, 132), (100, true, 572), (101, false, 948), (102, false, 858), (103, false, 440), (104, true, 836)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse145_subset r hr


end ProofLab.Erdos1011N41
