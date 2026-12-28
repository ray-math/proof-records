import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse231

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf462 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse231)
    (cert := [(0, true, 18), (2, true, 22), (4, true, 4), (5, true, 18), (6, true, 22), (7, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (14, true, 4), (15, true, 4), (17, true, 22), (18, true, 22), (20, true, 22), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 6), (27, true, 10), (28, true, 10), (30, true, 22), (33, true, 148), (34, true, 170), (36, true, 4), (38, true, 22), (39, true, 84), (42, true, 22), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 22), (51, true, 40), (52, true, 26), (53, true, 22), (55, true, 22), (56, true, 22), (57, true, 106), (60, true, 22), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 26), (66, true, 22), (67, true, 22), (70, true, 4), (71, true, 44), (73, true, 22), (75, true, 44), (76, true, 22), (78, true, 4), (79, true, 4), (80, true, 26), (81, true, 4), (82, true, 4), (84, true, 26), (85, true, 4), (86, true, 26), (87, true, 4), (88, true, 22), (89, true, 4), (90, true, 7), (92, true, 170), (93, true, 22), (95, true, 22), (96, true, 22), (98, false, 148), (99, true, 170), (100, true, 22), (101, true, 124), (102, true, 128), (109, false, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse231_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf463 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse231)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (19, true, 2), (21, true, 2), (26, true, 2), (29, true, 2), (30, true, 4), (31, true, 2), (32, true, 2), (33, true, 6), (35, true, 2), (37, true, 2), (40, true, 2), (41, true, 2), (42, true, 14), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 8), (52, true, 2), (53, true, 2), (54, true, 2), (58, true, 6), (59, true, 10), (65, true, 2), (68, true, 2), (69, true, 2), (72, true, 4), (73, true, 2), (74, true, 4), (77, true, 2), (80, true, 2), (83, true, 2), (86, true, 2), (87, true, 2), (90, true, 1), (91, true, 2), (92, true, 6), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (98, false, 6), (100, true, 6), (101, true, 14), (102, true, 6), (103, true, 2), (104, false, 2), (106, true, 2), (107, true, 14), (111, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse231_subset r hr


end ProofLab.Erdos1011N41
