import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse272

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf544 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse272)
    (cert := [(0, true, 120), (1, true, 120), (2, true, 31), (3, true, 11), (4, true, 120), (7, true, 89), (8, true, 120), (9, true, 120), (10, true, 89), (11, true, 120), (12, true, 120), (13, true, 120), (14, true, 20), (15, true, 16), (16, true, 15), (18, true, 31), (20, true, 20), (21, true, 120), (22, true, 120), (23, true, 20), (24, true, 140), (26, true, 31), (28, true, 31), (31, true, 19), (32, true, 12), (34, true, 31), (36, true, 1029), (38, true, 31), (39, true, 140), (41, true, 40), (42, true, 100), (43, true, 120), (44, true, 20), (45, true, 31), (47, true, 31), (49, true, 31), (52, true, 31), (54, true, 140), (55, true, 20), (56, true, 120), (57, true, 140), (59, true, 31), (60, true, 27), (62, true, 4), (64, true, 31), (65, true, 23), (66, true, 8), (69, true, 280), (73, true, 31), (75, true, 100), (76, true, 60), (77, true, 120), (81, true, 140), (82, true, 280), (83, true, 140), (84, true, 31), (86, true, 31), (89, true, 31), (92, true, 31), (94, true, 31), (98, true, 31), (99, true, 39), (100, true, 120), (101, true, 89), (102, true, 120), (103, true, 120), (104, true, 120), (105, true, 120), (106, true, 120), (107, true, 120), (109, true, 120), (110, true, 120), (112, false, 580), (116, false, 1029)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse272_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf545 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse272)
    (cert := [(2, true, 198), (5, true, 198), (6, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (16, true, 162), (17, true, 144), (19, true, 18), (20, true, 176), (21, true, 22), (23, true, 198), (24, true, 198), (25, true, 54), (26, true, 108), (27, true, 90), (29, true, 72), (30, true, 108), (31, true, 54), (33, true, 126), (34, true, 36), (35, true, 1422), (37, true, 162), (39, true, 198), (40, true, 176), (41, true, 22), (43, true, 198), (46, true, 162), (48, true, 162), (50, true, 162), (51, true, 162), (53, true, 198), (55, true, 198), (57, true, 198), (58, true, 162), (61, true, 162), (63, true, 162), (67, true, 162), (68, true, 44), (69, true, 22), (70, true, 110), (71, true, 220), (72, true, 162), (74, true, 44), (75, true, 22), (77, true, 110), (78, true, 220), (79, true, 22), (80, true, 220), (82, true, 396), (83, true, 198), (85, true, 162), (87, true, 36), (88, true, 126), (90, true, 162), (91, true, 90), (93, true, 72), (95, true, 36), (96, true, 126), (97, true, 63), (98, true, 36), (100, true, 198), (103, true, 198), (104, true, 198), (105, true, 198), (106, true, 198), (107, true, 198), (109, true, 198), (110, true, 198), (112, false, 792), (117, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse272_subset r hr


end ProofLab.Erdos1011N41
