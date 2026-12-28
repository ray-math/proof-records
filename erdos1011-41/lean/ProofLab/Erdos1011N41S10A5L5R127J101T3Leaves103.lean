import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse103

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf206 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse103)
    (cert := [(0, true, 198), (2, true, 198), (3, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (10, true, 162), (12, true, 162), (14, true, 198), (15, true, 198), (16, true, 198), (19, true, 162), (20, true, 162), (21, true, 162), (22, true, 162), (24, true, 198), (27, true, 108), (28, true, 54), (29, true, 198), (31, true, 198), (32, true, 198), (34, true, 162), (36, true, 18), (37, true, 144), (38, true, 144), (40, true, 18), (43, true, 162), (45, true, 66), (47, true, 132), (48, true, 110), (50, true, 88), (51, true, 198), (52, true, 36), (54, true, 126), (55, true, 162), (56, true, 162), (57, true, 162), (58, true, 220), (59, true, 154), (60, true, 22), (62, true, 54), (64, true, 36), (65, true, 36), (66, true, 36), (67, true, 22), (68, true, 110), (69, true, 22), (70, true, 22), (71, true, 220), (73, true, 22), (74, true, 220), (77, true, 396), (78, true, 198), (79, true, 162), (82, true, 72), (83, true, 90), (84, true, 162), (85, true, 162), (86, true, 162), (87, true, 63), (88, true, 36), (89, true, 198), (92, true, 198), (93, true, 198), (94, true, 198), (95, false, 1422), (96, true, 198), (97, true, 198), (100, true, 198), (101, false, 594), (103, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse103_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf207 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse103)
    (cert := [(0, true, 72), (1, true, 72), (4, true, 72), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 90), (9, true, 72), (10, true, 18), (11, true, 72), (12, true, 162), (13, true, 162), (15, true, 162), (16, true, 162), (17, true, 72), (18, true, 18), (19, true, 72), (20, true, 162), (21, true, 162), (22, true, 162), (23, true, 1062), (25, true, 90), (26, true, 162), (29, true, 162), (30, true, 28), (31, true, 134), (32, true, 162), (33, true, 162), (35, true, 162), (39, true, 162), (41, true, 18), (42, true, 72), (44, true, 72), (46, true, 28), (47, true, 134), (48, true, 106), (49, true, 56), (51, true, 162), (53, true, 162), (55, true, 162), (56, true, 162), (57, true, 162), (58, true, 106), (59, true, 28), (61, true, 190), (63, true, 162), (68, true, 84), (71, true, 190), (72, true, 50), (73, true, 118), (74, true, 190), (75, true, 84), (76, true, 6), (77, true, 324), (78, true, 162), (80, true, 162), (81, true, 18), (82, true, 72), (83, true, 72), (84, true, 162), (85, true, 162), (86, true, 162), (87, true, 81), (90, true, 72), (91, true, 72), (93, true, 72), (94, true, 72), (95, false, 1548), (96, true, 72), (97, true, 72), (98, false, 90), (100, true, 72), (101, false, 576), (103, false, 90), (104, false, 1062)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse103_subset r hr


end ProofLab.Erdos1011N41
