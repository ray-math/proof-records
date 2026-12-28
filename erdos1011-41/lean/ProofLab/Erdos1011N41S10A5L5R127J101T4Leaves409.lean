import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse409

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf818 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse409)
    (cert := [(0, true, 22), (1, true, 22), (4, true, 22), (6, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 6), (13, true, 4), (14, true, 8), (16, true, 18), (17, true, 22), (19, true, 22), (20, true, 22), (22, true, 4), (23, true, 10), (25, true, 4), (26, true, 4), (28, true, 10), (30, true, 4), (32, true, 18), (34, true, 18), (37, true, 22), (38, true, 22), (39, true, 22), (40, true, 66), (41, true, 158), (42, true, 18), (44, true, 22), (45, true, 22), (47, true, 44), (49, true, 18), (51, true, 14), (52, true, 4), (53, true, 18), (54, true, 18), (55, true, 22), (58, true, 22), (59, true, 22), (61, true, 18), (64, true, 18), (65, true, 18), (66, true, 18), (68, true, 22), (69, true, 22), (70, true, 18), (71, true, 44), (73, true, 22), (75, true, 44), (80, true, 18), (81, true, 18), (82, true, 18), (84, true, 6), (85, true, 12), (87, true, 18), (88, true, 7), (89, true, 4), (90, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (98, true, 44), (99, true, 22), (101, false, 158), (105, false, 22), (106, true, 66), (107, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse409_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf819 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse409)
    (cert := [(0, true, 110), (2, true, 110), (3, true, 110), (5, true, 110), (7, true, 110), (8, true, 110), (10, true, 110), (11, true, 110), (12, true, 30), (13, true, 40), (15, true, 70), (17, true, 110), (18, true, 110), (20, true, 22), (21, true, 88), (24, true, 70), (27, true, 10), (28, true, 50), (29, true, 10), (31, true, 70), (33, true, 30), (35, true, 40), (36, true, 660), (37, true, 110), (38, true, 110), (39, true, 110), (41, true, 700), (42, true, 70), (43, true, 110), (46, true, 110), (48, true, 110), (49, true, 70), (50, true, 40), (51, true, 30), (53, true, 70), (54, true, 70), (56, true, 110), (57, true, 110), (60, true, 110), (61, true, 70), (62, true, 30), (63, true, 40), (65, true, 70), (66, true, 70), (67, true, 220), (70, true, 70), (71, true, 132), (72, true, 88), (73, true, 110), (74, true, 22), (76, true, 44), (77, true, 22), (78, true, 132), (79, true, 44), (80, true, 70), (81, true, 70), (83, true, 70), (86, true, 70), (87, true, 70), (88, true, 15), (89, true, 40), (90, true, 110), (91, true, 110), (92, true, 110), (93, true, 110), (94, true, 110), (95, true, 110), (98, true, 220), (99, true, 110), (101, false, 700), (105, false, 110), (108, false, 660)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse409_subset r hr


end ProofLab.Erdos1011N41
