import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse375

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf750 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse375)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 6), (8, true, 8), (9, true, 6), (10, true, 16), (11, true, 16), (13, true, 18), (14, true, 8), (15, true, 14), (16, true, 12), (17, true, 14), (18, true, 12), (19, true, 16), (20, true, 16), (22, true, 16), (24, true, 4), (25, true, 12), (26, true, 108), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 90), (31, true, 76), (32, true, 20), (33, true, 16), (34, true, 88), (39, true, 26), (40, true, 26), (42, true, 26), (43, true, 72), (44, true, 16), (46, true, 16), (49, true, 16), (50, true, 16), (51, true, 20), (52, true, 6), (53, true, 12), (55, true, 14), (56, true, 26), (57, true, 16), (58, true, 4), (59, true, 12), (60, true, 16), (61, true, 4), (62, true, 4), (63, true, 8), (64, true, 2), (65, true, 50), (67, true, 16), (69, true, 52), (71, true, 26), (72, true, 52), (73, true, 20), (74, true, 6), (75, true, 16), (77, true, 16), (78, true, 12), (79, true, 4), (81, true, 16), (83, true, 16), (84, true, 3), (85, true, 10), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (91, true, 108), (93, false, 72), (94, true, 20), (95, true, 76), (96, true, 20), (99, true, 20), (100, true, 20), (101, false, 90), (102, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse375_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf751 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse375)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (10, true, 6), (11, true, 2), (12, true, 4), (14, true, 10), (15, true, 10), (18, true, 10), (19, true, 6), (21, true, 6), (23, true, 6), (25, true, 6), (28, true, 10), (30, true, 20), (31, true, 54), (32, true, 10), (33, true, 6), (35, true, 10), (36, true, 10), (37, true, 30), (38, true, 10), (40, true, 10), (41, true, 10), (43, true, 50), (45, true, 6), (47, true, 6), (48, true, 6), (50, true, 6), (51, true, 10), (54, true, 10), (56, true, 10), (57, true, 6), (58, true, 4), (59, true, 2), (60, true, 6), (63, true, 6), (64, true, 10), (66, true, 10), (68, true, 6), (69, true, 20), (70, true, 10), (72, true, 20), (73, true, 10), (76, true, 6), (77, true, 6), (79, true, 4), (80, true, 2), (81, true, 4), (82, true, 2), (83, true, 6), (84, true, 1), (85, true, 4), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (93, false, 50), (94, true, 10), (95, true, 54), (99, true, 10), (101, false, 20), (102, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse375_subset r hr


end ProofLab.Erdos1011N41
