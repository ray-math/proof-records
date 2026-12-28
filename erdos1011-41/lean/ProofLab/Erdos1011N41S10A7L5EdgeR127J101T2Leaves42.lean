import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse42)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 8), (15, true, 10), (16, true, 2), (30, true, 6), (31, true, 4), (32, true, 2), (34, true, 6), (45, true, 10), (50, true, 10), (51, true, 6), (53, true, 10), (54, true, 6), (58, true, 10), (62, true, 10), (65, true, 6), (66, true, 10), (67, true, 10), (68, true, 6), (69, true, 6), (74, true, 4), (75, true, 2), (76, true, 10), (79, true, 10), (80, true, 4), (81, true, 2), (82, true, 2), (84, true, 10), (85, true, 2), (86, true, 4), (87, true, 2), (91, true, 10), (94, true, 1), (95, true, 4), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (103, true, 10), (105, true, 10), (106, true, 10), (107, false, 6), (108, true, 20), (111, true, 10), (113, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse42_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse42)
    (cert := [(1, true, 30), (3, true, 38), (5, true, 38), (6, true, 248), (7, true, 256), (8, true, 38), (9, true, 38), (10, true, 474), (11, true, 38), (12, true, 38), (13, true, 256), (14, true, 38), (16, true, 16), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 4), (28, true, 4), (29, true, 30), (31, true, 30), (33, true, 30), (35, true, 8), (36, true, 8), (37, true, 6), (38, true, 2), (39, true, 6), (40, true, 2), (41, true, 8), (42, true, 218), (43, true, 8), (44, true, 30), (45, true, 248), (46, true, 8), (47, true, 218), (48, true, 8), (49, true, 38), (52, true, 30), (53, true, 30), (55, true, 30), (56, true, 128), (57, true, 8), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 38), (63, true, 38), (64, true, 30), (66, true, 30), (68, true, 30), (69, true, 30), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (76, true, 30), (77, true, 8), (78, true, 22), (80, true, 60), (83, true, 30), (86, true, 60), (88, true, 38), (89, true, 8), (90, true, 8), (92, true, 30), (93, true, 8), (94, true, 15), (96, true, 38), (97, true, 38), (98, true, 30), (99, true, 30), (100, true, 30), (101, true, 8), (103, true, 30), (105, true, 38), (106, true, 76), (107, false, 30), (108, true, 30), (109, true, 128), (111, true, 248), (112, true, 30), (113, false, 218), (114, false, 218)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse42_subset r hr


end ProofLab.Erdos1011N41
