import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse187

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf374 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse187)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 72), (8, true, 54), (9, true, 126), (10, true, 198), (11, true, 132), (12, true, 66), (13, true, 198), (14, true, 108), (15, true, 18), (16, true, 72), (17, true, 54), (18, true, 126), (21, true, 126), (22, true, 1062), (25, true, 198), (26, true, 126), (28, true, 198), (29, true, 88), (30, true, 110), (31, true, 198), (32, true, 126), (34, true, 126), (36, true, 126), (38, true, 90), (40, true, 36), (41, true, 22), (42, true, 176), (43, true, 88), (44, true, 110), (45, true, 198), (46, true, 126), (48, true, 126), (50, true, 126), (53, true, 126), (54, true, 220), (55, true, 22), (56, true, 154), (57, true, 126), (59, true, 132), (60, true, 220), (61, true, 44), (62, true, 22), (63, true, 220), (64, true, 396), (65, true, 198), (68, true, 126), (71, true, 126), (73, true, 126), (74, true, 126), (76, true, 72), (77, true, 18), (78, true, 36), (79, true, 27), (80, true, 72), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (88, true, 198), (89, true, 198), (90, true, 198), (91, false, 594), (93, false, 1062), (94, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse187_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf375 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse187)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (7, true, 18), (8, true, 108), (9, true, 126), (10, true, 198), (11, true, 132), (12, true, 66), (13, true, 198), (14, true, 54), (15, true, 72), (17, true, 126), (18, true, 36), (19, true, 90), (20, true, 126), (23, true, 198), (24, true, 1062), (27, true, 126), (28, true, 198), (29, true, 88), (30, true, 110), (31, true, 198), (33, true, 126), (35, true, 126), (37, true, 126), (39, true, 126), (41, true, 22), (42, true, 176), (43, true, 88), (44, true, 110), (45, true, 198), (47, true, 126), (49, true, 126), (51, true, 126), (52, true, 126), (54, true, 220), (55, true, 22), (56, true, 154), (58, true, 126), (59, true, 132), (60, true, 220), (61, true, 44), (62, true, 22), (63, true, 220), (64, true, 396), (65, true, 198), (66, true, 36), (67, true, 72), (69, true, 18), (70, true, 126), (72, true, 126), (75, true, 126), (76, true, 54), (78, true, 72), (79, true, 27), (80, true, 72), (81, true, 198), (82, true, 198), (83, true, 198), (84, true, 198), (85, true, 198), (88, true, 198), (89, true, 198), (90, true, 198), (91, false, 594), (93, true, 198), (94, false, 1062)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse187_subset r hr


end ProofLab.Erdos1011N41
