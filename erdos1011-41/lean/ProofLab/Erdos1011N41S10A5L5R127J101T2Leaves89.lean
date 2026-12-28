import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse89

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf178 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse89)
    (cert := [(0, true, 16), (1, true, 36), (2, true, 272), (3, true, 36), (4, true, 272), (5, true, 16), (8, true, 20), (9, true, 20), (10, true, 36), (11, true, 36), (12, true, 36), (13, true, 18), (14, true, 18), (17, true, 16), (18, true, 4), (20, true, 12), (21, true, 18), (22, true, 36), (23, true, 54), (25, true, 18), (26, true, 36), (27, true, 16), (29, true, 16), (31, true, 16), (36, true, 16), (37, true, 396), (39, true, 272), (40, true, 198), (41, true, 36), (45, true, 36), (46, true, 16), (47, true, 54), (49, true, 36), (50, true, 36), (51, true, 272), (52, true, 54), (54, true, 236), (55, true, 54), (56, true, 16), (57, true, 16), (58, true, 16), (60, true, 16), (62, true, 36), (63, true, 18), (64, true, 36), (65, true, 18), (66, true, 54), (67, true, 16), (68, true, 16), (69, true, 16), (70, true, 16), (72, true, 108), (74, true, 16), (75, true, 108), (76, true, 16), (77, true, 38), (78, true, 108), (79, true, 36), (80, true, 18), (81, true, 16), (82, true, 8), (83, true, 8), (84, true, 16), (85, true, 12), (86, true, 4), (89, true, 16), (91, true, 16), (92, true, 11), (93, true, 36), (94, true, 20), (95, true, 20), (96, true, 36), (97, true, 36), (98, true, 36), (99, false, 396), (101, true, 272), (102, false, 198), (103, false, 236), (105, true, 36), (106, true, 36), (107, true, 344)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse89_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf179 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse89)
    (cert := [(2, true, 572), (3, true, 132), (4, true, 572), (6, true, 132), (7, true, 132), (10, true, 132), (12, true, 132), (13, true, 66), (14, true, 66), (15, true, 84), (16, true, 24), (19, true, 108), (21, true, 198), (23, true, 66), (24, true, 132), (25, true, 66), (26, true, 132), (27, true, 108), (28, true, 108), (30, true, 48), (31, true, 24), (32, true, 12), (33, true, 24), (34, true, 24), (35, true, 60), (36, true, 24), (37, true, 1520), (38, true, 132), (40, true, 858), (42, true, 132), (43, true, 572), (44, true, 132), (46, true, 108), (48, true, 198), (53, true, 198), (54, true, 440), (55, true, 198), (56, true, 108), (57, true, 108), (58, true, 108), (59, true, 60), (61, true, 48), (62, true, 132), (63, true, 66), (64, true, 132), (65, true, 66), (66, true, 198), (67, true, 108), (68, true, 108), (69, true, 108), (71, true, 108), (72, true, 220), (73, true, 176), (74, true, 108), (75, true, 396), (76, true, 154), (77, true, 44), (78, true, 396), (80, true, 198), (81, true, 108), (83, true, 108), (84, true, 108), (86, true, 24), (87, true, 84), (88, true, 108), (90, true, 9), (91, true, 90), (93, true, 132), (94, true, 132), (95, true, 132), (97, true, 132), (98, true, 132), (99, false, 1520), (100, true, 132), (102, false, 858), (103, false, 440), (104, true, 836)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse89_subset r hr


end ProofLab.Erdos1011N41
