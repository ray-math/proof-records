import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse39)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (13, true, 1), (14, true, 1), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 4), (22, true, 4), (24, true, 4), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 8), (35, true, 2), (36, true, 20), (37, true, 38), (38, true, 2), (40, true, 2), (42, true, 46), (44, true, 4), (45, true, 4), (46, true, 4), (48, true, 4), (51, true, 4), (52, true, 8), (53, true, 2), (55, true, 2), (56, true, 18), (59, true, 4), (61, true, 2), (65, true, 6), (66, true, 2), (68, true, 6), (69, true, 4), (70, true, 4), (71, true, 8), (72, true, 2), (73, true, 2), (74, true, 4), (75, true, 8), (76, true, 4), (77, true, 8), (81, true, 8), (83, true, 8), (85, true, 2), (87, true, 2), (91, true, 4), (99, true, 2), (102, true, 2), (104, true, 1), (105, true, 2), (106, true, 20), (107, false, 38), (108, true, 2), (109, false, 4), (112, false, 4), (113, false, 46), (114, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse39_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(933, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse39)
    (cert := [(2, true, 15), (3, true, 15), (7, true, 15), (8, true, 15), (9, true, 15), (11, true, 15), (12, true, 15), (15, true, 3), (17, true, 30), (18, true, 15), (19, true, 15), (21, true, 3), (23, true, 3), (25, true, 3), (26, true, 3), (28, true, 3), (31, true, 6), (32, true, 12), (33, true, 15), (34, true, 30), (37, true, 135), (38, true, 30), (39, true, 120), (41, true, 30), (42, true, 24), (43, true, 3), (45, true, 3), (47, true, 3), (49, true, 3), (50, true, 3), (52, true, 33), (54, true, 30), (57, true, 15), (58, true, 15), (59, true, 3), (60, true, 5), (61, true, 25), (62, true, 35), (63, true, 10), (64, true, 5), (65, true, 10), (66, true, 30), (67, true, 60), (69, true, 3), (70, true, 3), (71, true, 33), (73, true, 3), (74, true, 3), (75, true, 33), (76, true, 3), (77, true, 27), (78, true, 6), (79, true, 12), (80, true, 15), (81, true, 6), (82, true, 33), (84, true, 30), (86, true, 5), (87, true, 10), (88, true, 35), (89, true, 5), (90, true, 5), (92, true, 20), (93, true, 15), (94, true, 35), (95, true, 15), (96, true, 15), (97, true, 3), (98, true, 12), (100, true, 15), (101, true, 15), (102, true, 12), (103, true, 15), (107, false, 135), (109, false, 3), (112, false, 3), (113, false, 24), (114, true, 30), (115, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse39_subset r hr


end ProofLab.Erdos1011N41
