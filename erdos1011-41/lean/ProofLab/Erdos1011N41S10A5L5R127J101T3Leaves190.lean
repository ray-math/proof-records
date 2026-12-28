import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse190

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf380 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse190)
    (cert := [(2, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 42), (12, true, 16), (13, true, 6), (14, true, 10), (15, true, 42), (18, true, 42), (20, true, 42), (22, true, 16), (24, true, 10), (25, true, 6), (26, true, 14), (27, true, 2), (29, true, 16), (30, true, 42), (33, true, 42), (34, true, 42), (36, true, 10), (37, true, 6), (39, true, 42), (40, true, 42), (42, true, 42), (44, true, 16), (46, true, 16), (48, true, 16), (51, true, 12), (52, true, 4), (53, true, 42), (55, true, 42), (56, true, 42), (57, true, 16), (60, true, 16), (62, true, 16), (64, true, 16), (68, true, 42), (69, true, 42), (70, true, 16), (75, true, 42), (76, true, 42), (78, true, 42), (79, true, 84), (80, true, 42), (81, true, 16), (83, true, 16), (85, true, 12), (86, true, 4), (88, true, 16), (91, true, 16), (94, true, 16), (95, true, 5), (96, true, 42), (97, true, 42), (98, true, 42), (99, true, 42), (100, true, 84), (101, true, 42), (102, true, 84), (103, false, 84), (105, true, 84), (106, true, 84), (107, true, 84), (108, true, 42), (110, false, 126), (111, false, 42), (112, true, 42), (113, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse190_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf381 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse190)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 72), (11, true, 54), (13, true, 72), (14, true, 54), (16, true, 198), (17, true, 198), (19, true, 198), (21, true, 18), (22, true, 108), (23, true, 126), (26, true, 126), (28, true, 126), (31, true, 198), (32, true, 1062), (35, true, 126), (38, true, 198), (41, true, 198), (42, true, 198), (43, true, 126), (45, true, 126), (47, true, 126), (49, true, 54), (50, true, 72), (54, true, 198), (55, true, 198), (56, true, 198), (58, true, 126), (59, true, 126), (61, true, 126), (63, true, 126), (65, true, 22), (66, true, 22), (67, true, 220), (68, true, 110), (69, true, 22), (71, true, 126), (72, true, 22), (73, true, 220), (74, true, 22), (75, true, 110), (76, true, 22), (77, true, 22), (78, true, 220), (79, true, 396), (80, true, 198), (82, true, 126), (84, true, 126), (87, true, 126), (88, true, 36), (89, true, 18), (90, true, 72), (92, true, 126), (93, true, 27), (94, true, 72), (96, true, 198), (99, true, 198), (100, true, 198), (102, true, 198), (105, true, 198), (106, true, 198), (108, true, 198), (110, false, 594), (111, true, 198), (112, false, 1062)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse190_subset r hr


end ProofLab.Erdos1011N41
