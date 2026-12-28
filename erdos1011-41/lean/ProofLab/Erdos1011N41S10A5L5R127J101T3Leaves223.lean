import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse223

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf446 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse223)
    (cert := [(0, true, 21), (1, true, 60), (2, true, 60), (4, true, 39), (5, true, 60), (7, true, 60), (9, true, 60), (10, true, 60), (12, true, 60), (13, true, 60), (15, true, 54), (16, true, 54), (18, true, 50), (20, true, 6), (22, true, 6), (25, true, 110), (28, true, 110), (31, true, 110), (33, true, 6), (35, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 60), (41, true, 10), (42, true, 40), (43, true, 60), (44, true, 30), (45, true, 20), (46, true, 60), (47, true, 50), (49, true, 3), (50, true, 3), (51, true, 6), (53, true, 6), (55, true, 6), (57, true, 60), (58, true, 50), (60, true, 60), (61, true, 30), (62, true, 20), (63, true, 60), (64, true, 10), (65, true, 40), (67, true, 6), (68, true, 6), (70, true, 6), (72, true, 6), (74, true, 220), (76, true, 6), (78, true, 220), (80, true, 110), (82, true, 220), (84, true, 110), (88, true, 6), (89, true, 6), (91, true, 6), (93, true, 6), (95, true, 6), (97, true, 6), (98, true, 49), (100, true, 60), (101, true, 60), (102, true, 6), (103, true, 60), (104, true, 60), (105, false, 50), (106, true, 60), (111, false, 1214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse223_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf447 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse223)
    (cert := [(0, true, 18), (2, true, 60), (3, true, 42), (6, true, 54), (7, true, 60), (8, true, 60), (9, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 51), (17, true, 60), (18, true, 50), (19, true, 6), (21, true, 6), (23, true, 30), (24, true, 60), (25, true, 20), (26, true, 50), (27, true, 60), (29, true, 10), (30, true, 60), (31, true, 40), (32, true, 6), (34, true, 3), (35, true, 3), (36, true, 6), (38, true, 6), (39, true, 6), (40, true, 30), (41, true, 60), (42, true, 20), (43, true, 10), (44, true, 60), (45, true, 40), (46, true, 50), (47, true, 60), (48, true, 6), (52, true, 6), (54, true, 6), (56, true, 6), (59, true, 110), (62, true, 110), (65, true, 110), (66, true, 6), (69, true, 6), (71, true, 6), (73, true, 6), (75, true, 220), (77, true, 6), (79, true, 220), (81, true, 110), (83, true, 220), (84, true, 60), (85, true, 50), (86, true, 3), (87, true, 3), (90, true, 6), (92, true, 6), (94, true, 6), (96, true, 6), (97, true, 6), (98, true, 49), (99, true, 60), (101, true, 60), (102, true, 9), (103, true, 60), (104, true, 60), (106, true, 60), (112, false, 1264)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse223_subset r hr


end ProofLab.Erdos1011N41
