import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse87

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf174 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse87)
    (cert := [(0, true, 70), (1, true, 70), (3, true, 60), (4, true, 70), (6, true, 70), (7, true, 10), (8, true, 70), (9, true, 70), (12, true, 28), (14, true, 28), (16, true, 40), (17, true, 40), (19, true, 10), (21, true, 30), (23, true, 28), (24, true, 28), (25, true, 28), (26, true, 28), (27, true, 42), (28, true, 70), (30, true, 70), (31, true, 70), (32, true, 28), (34, true, 40), (36, true, 10), (38, true, 30), (39, true, 40), (41, true, 28), (43, true, 14), (44, true, 14), (47, true, 28), (49, true, 28), (52, true, 40), (54, true, 40), (56, true, 40), (58, true, 28), (60, true, 28), (62, true, 28), (64, true, 28), (65, true, 30), (67, true, 70), (69, true, 10), (70, true, 14), (72, true, 14), (73, true, 10), (74, true, 70), (75, true, 30), (81, true, 10), (84, true, 20), (85, true, 30), (87, true, 40), (88, true, 20), (89, true, 10), (91, true, 28), (93, true, 28), (95, true, 28), (96, true, 28), (98, true, 28), (100, true, 5), (101, true, 28), (102, true, 2), (103, true, 70), (104, true, 70), (105, true, 70), (106, true, 70), (107, true, 70), (108, false, 280), (110, true, 70), (111, true, 70), (113, true, 70), (114, true, 70), (115, true, 70), (116, true, 42), (117, true, 70), (118, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse87_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf175 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse87)
    (cert := [(0, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (13, true, 3), (14, true, 6), (15, true, 6), (18, true, 6), (19, true, 3), (20, true, 3), (22, true, 3), (23, true, 3), (24, true, 6), (25, true, 6), (26, true, 6), (29, true, 27), (33, true, 6), (35, true, 6), (37, true, 6), (40, true, 6), (42, true, 6), (45, true, 3), (46, true, 3), (48, true, 6), (50, true, 6), (51, true, 6), (53, true, 1), (54, true, 1), (55, true, 4), (57, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (63, true, 6), (65, true, 1), (66, true, 7), (68, true, 4), (70, true, 3), (71, true, 3), (73, true, 7), (76, true, 2), (77, true, 3), (78, true, 4), (79, true, 7), (80, true, 1), (82, true, 1), (83, true, 1), (86, true, 12), (90, true, 6), (92, true, 6), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (99, true, 3), (103, true, 3), (104, true, 3), (106, true, 3), (108, false, 39), (110, true, 3), (111, true, 3), (112, true, 3), (113, false, 57), (114, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse87_subset r hr


end ProofLab.Erdos1011N41
