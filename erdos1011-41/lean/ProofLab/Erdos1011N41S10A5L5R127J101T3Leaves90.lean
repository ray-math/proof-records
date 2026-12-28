import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse90

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf180 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse90)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 126), (14, true, 126), (15, true, 198), (18, true, 198), (19, true, 198), (21, true, 54), (22, true, 72), (23, true, 126), (24, true, 126), (25, true, 126), (26, true, 198), (28, true, 594), (29, true, 126), (31, true, 198), (32, true, 66), (33, true, 132), (35, true, 198), (36, true, 108), (37, true, 18), (38, true, 90), (40, true, 36), (42, true, 90), (43, true, 36), (44, true, 18), (45, true, 108), (46, true, 88), (48, true, 110), (50, true, 88), (51, true, 110), (52, true, 198), (55, true, 126), (56, true, 126), (57, true, 126), (58, true, 126), (59, true, 22), (60, true, 132), (61, true, 220), (62, true, 22), (64, true, 72), (67, true, 54), (68, true, 154), (69, true, 22), (70, true, 220), (72, true, 22), (73, true, 220), (77, true, 396), (79, true, 198), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (85, true, 27), (86, true, 72), (90, true, 198), (91, true, 198), (92, true, 198), (93, true, 198), (94, false, 1062), (96, true, 198), (97, true, 198), (98, true, 198), (99, true, 198), (100, true, 198), (101, false, 594)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse90_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf181 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse90)
    (cert := [(2, true, 10), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 40), (7, true, 90), (8, true, 40), (9, true, 50), (10, true, 90), (11, true, 90), (12, true, 90), (13, true, 40), (14, true, 40), (15, true, 50), (16, true, 40), (17, true, 90), (19, true, 18), (20, true, 72), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 40), (26, true, 90), (27, true, 590), (29, true, 40), (30, true, 90), (33, true, 90), (34, true, 90), (36, true, 40), (39, true, 40), (41, true, 30), (42, true, 10), (45, true, 40), (47, true, 90), (49, true, 54), (51, true, 36), (52, true, 18), (53, true, 72), (54, true, 40), (56, true, 40), (57, true, 40), (58, true, 40), (61, true, 180), (63, true, 20), (65, true, 10), (66, true, 10), (69, true, 36), (70, true, 36), (71, true, 108), (74, true, 90), (75, true, 18), (76, true, 90), (77, true, 108), (78, true, 90), (80, true, 40), (81, true, 40), (82, true, 40), (83, true, 40), (84, true, 40), (86, true, 40), (87, true, 5), (88, true, 90), (89, true, 90), (91, true, 90), (92, true, 90), (93, true, 90), (94, false, 350), (96, true, 90), (97, true, 90), (98, true, 90), (99, true, 90), (100, true, 90), (102, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse90_subset r hr


end ProofLab.Erdos1011N41
