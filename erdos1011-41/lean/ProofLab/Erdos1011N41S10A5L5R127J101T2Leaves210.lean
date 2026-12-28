import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse210

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf420 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse210)
    (cert := [(2, true, 38), (4, true, 38), (5, true, 38), (7, true, 38), (8, true, 38), (10, true, 38), (11, true, 10), (13, true, 28), (14, true, 38), (15, true, 28), (17, true, 38), (20, true, 10), (22, true, 2), (23, true, 8), (24, true, 38), (26, true, 38), (28, true, 38), (30, true, 10), (32, true, 10), (34, true, 10), (36, true, 6), (37, true, 4), (39, true, 38), (40, true, 38), (41, true, 218), (42, true, 38), (43, true, 218), (44, true, 10), (47, true, 38), (48, true, 38), (49, true, 180), (51, true, 10), (53, true, 10), (54, true, 10), (56, true, 10), (58, true, 38), (60, true, 38), (62, true, 38), (63, true, 10), (65, true, 10), (66, true, 10), (69, true, 10), (71, true, 180), (72, true, 38), (74, true, 38), (75, true, 38), (77, true, 8), (78, true, 2), (79, true, 76), (80, true, 38), (81, true, 76), (83, true, 38), (85, true, 8), (87, true, 2), (89, true, 10), (90, true, 10), (93, true, 10), (95, true, 10), (96, true, 10), (97, true, 9), (99, true, 38), (100, true, 38), (102, true, 38), (103, true, 38), (104, true, 38), (106, true, 38), (110, true, 256), (111, true, 218), (112, false, 218), (113, false, 218)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse210_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf421 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse210)
    (cert := [(0, true, 38), (1, true, 38), (3, true, 38), (6, true, 38), (8, true, 38), (9, true, 20), (10, true, 18), (12, true, 10), (13, true, 38), (14, true, 28), (16, true, 38), (18, true, 28), (19, true, 10), (21, true, 10), (25, true, 38), (26, true, 18), (27, true, 20), (29, true, 38), (31, true, 10), (32, true, 8), (33, true, 2), (35, true, 10), (36, true, 4), (38, true, 6), (39, true, 38), (40, true, 38), (41, true, 218), (42, true, 38), (43, true, 218), (45, true, 10), (46, true, 38), (48, true, 38), (50, true, 38), (51, true, 10), (52, true, 10), (54, true, 2), (55, true, 8), (57, true, 10), (59, true, 38), (60, true, 38), (61, true, 180), (63, true, 10), (64, true, 10), (67, true, 10), (68, true, 10), (70, true, 38), (71, true, 38), (72, true, 142), (73, true, 38), (76, true, 38), (77, true, 6), (78, true, 4), (79, true, 76), (80, true, 38), (82, true, 76), (84, true, 38), (86, true, 10), (88, true, 10), (91, true, 10), (92, true, 10), (94, true, 10), (96, true, 10), (97, true, 9), (98, true, 38), (101, true, 38), (102, true, 38), (103, true, 38), (104, true, 38), (106, true, 38), (110, true, 256), (111, true, 218), (112, false, 218), (114, false, 218)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse210_subset r hr


end ProofLab.Erdos1011N41
