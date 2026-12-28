import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse214

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf428 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse214)
    (cert := [(0, true, 108), (1, true, 108), (2, true, 108), (3, true, 108), (4, true, 108), (5, true, 108), (6, true, 18), (7, true, 108), (8, true, 18), (10, true, 36), (11, true, 90), (12, true, 126), (13, true, 126), (14, true, 126), (16, true, 54), (17, true, 72), (18, true, 108), (19, true, 18), (20, true, 18), (21, true, 108), (22, true, 18), (23, true, 108), (24, true, 306), (25, true, 1152), (28, true, 126), (29, true, 126), (30, true, 48), (31, true, 78), (32, true, 18), (33, true, 108), (35, true, 126), (37, true, 126), (38, true, 126), (39, true, 126), (41, true, 46), (42, true, 80), (43, true, 64), (44, true, 62), (45, true, 126), (47, true, 126), (49, true, 126), (50, true, 126), (51, true, 126), (54, true, 96), (55, true, 140), (56, true, 16), (58, true, 126), (59, true, 94), (60, true, 16), (61, true, 142), (62, true, 34), (63, true, 142), (64, true, 16), (65, true, 2), (66, true, 252), (67, true, 108), (68, true, 18), (69, true, 36), (70, true, 90), (72, true, 126), (74, true, 126), (76, true, 126), (78, true, 18), (80, true, 108), (81, true, 63), (83, true, 108), (84, true, 108), (85, true, 108), (86, true, 108), (87, true, 108), (89, true, 108), (90, true, 90), (91, false, 414), (92, false, 306), (94, false, 1152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse214_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf429 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse214)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 162), (9, true, 36), (11, true, 126), (12, true, 198), (13, true, 198), (14, true, 198), (15, true, 36), (16, true, 18), (17, true, 108), (18, true, 162), (21, true, 162), (22, true, 18), (23, true, 144), (24, true, 1422), (26, true, 198), (27, true, 162), (29, true, 198), (30, true, 66), (31, true, 132), (33, true, 198), (34, true, 162), (36, true, 162), (38, true, 162), (40, true, 162), (41, true, 88), (42, true, 110), (43, true, 88), (44, true, 110), (45, true, 198), (46, true, 162), (48, true, 162), (50, true, 162), (52, true, 162), (53, true, 22), (54, true, 132), (55, true, 220), (56, true, 22), (57, true, 162), (59, true, 154), (60, true, 22), (61, true, 220), (62, true, 22), (63, true, 220), (66, true, 396), (67, true, 198), (69, true, 162), (71, true, 90), (73, true, 72), (74, true, 162), (75, true, 162), (77, true, 54), (78, true, 36), (79, true, 36), (80, true, 36), (81, true, 63), (82, true, 36), (83, true, 198), (84, true, 198), (85, true, 198), (86, true, 198), (87, true, 198), (89, true, 198), (90, true, 198), (91, false, 594), (92, false, 1422), (94, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse214_subset r hr


end ProofLab.Erdos1011N41
