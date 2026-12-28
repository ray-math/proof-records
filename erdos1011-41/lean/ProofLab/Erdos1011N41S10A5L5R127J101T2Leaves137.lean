import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse137

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf274 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse137)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (4, true, 110), (5, true, 110), (7, true, 110), (8, true, 110), (10, true, 110), (11, true, 110), (13, true, 10), (14, true, 60), (15, true, 10), (16, true, 60), (17, true, 110), (19, true, 110), (20, true, 110), (22, true, 40), (23, true, 30), (24, true, 70), (25, true, 70), (27, true, 70), (28, true, 110), (29, true, 660), (30, true, 700), (35, true, 110), (37, true, 70), (38, true, 110), (39, true, 110), (40, true, 110), (43, true, 70), (44, true, 70), (45, true, 70), (47, true, 70), (49, true, 110), (51, true, 110), (52, true, 110), (54, true, 70), (55, true, 20), (56, true, 50), (57, true, 70), (59, true, 70), (61, true, 220), (62, true, 40), (63, true, 30), (64, true, 110), (66, true, 110), (67, true, 110), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 132), (74, true, 22), (75, true, 110), (79, true, 70), (81, true, 70), (82, true, 20), (83, true, 50), (84, true, 70), (88, true, 70), (89, true, 15), (90, true, 40), (92, true, 110), (93, true, 110), (94, true, 110), (95, true, 110), (96, true, 110), (97, true, 110), (98, false, 660), (103, true, 110), (104, false, 700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse137_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf275 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse137)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 2), (4, true, 8), (5, true, 7), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 40), (11, true, 10), (12, true, 2), (14, true, 1), (16, true, 3), (17, true, 8), (18, true, 2), (19, true, 10), (20, true, 10), (21, true, 2), (22, true, 1), (24, true, 3), (25, true, 2), (26, true, 1), (27, true, 3), (28, true, 10), (29, true, 57), (31, true, 80), (32, true, 30), (33, true, 40), (34, true, 50), (35, true, 10), (36, true, 3), (38, true, 10), (39, true, 10), (41, true, 10), (42, true, 3), (44, true, 3), (46, true, 3), (48, true, 3), (49, true, 10), (50, true, 10), (52, true, 10), (53, true, 3), (55, true, 3), (58, true, 3), (60, true, 3), (61, true, 20), (62, true, 3), (65, true, 20), (67, true, 10), (72, true, 10), (74, true, 10), (76, true, 10), (77, true, 1), (78, true, 2), (80, true, 3), (82, true, 3), (85, true, 2), (86, true, 1), (87, true, 3), (90, true, 3), (91, true, 2), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, false, 57), (99, false, 30), (100, false, 40), (103, true, 60), (104, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse137_subset r hr


end ProofLab.Erdos1011N41
