import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse192

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf384 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse192)
    (cert := [(0, true, 27), (1, true, 60), (2, true, 60), (5, true, 33), (7, true, 60), (9, true, 60), (15, true, 60), (16, true, 54), (17, true, 60), (18, true, 60), (19, true, 60), (20, true, 50), (21, true, 6), (23, true, 3), (24, true, 3), (25, true, 60), (26, true, 30), (27, true, 20), (28, true, 60), (29, true, 50), (31, true, 60), (32, true, 10), (33, true, 40), (35, true, 6), (36, true, 6), (38, true, 6), (40, true, 6), (43, true, 6), (45, true, 110), (47, true, 110), (49, true, 110), (50, true, 6), (51, true, 6), (53, true, 6), (55, true, 6), (56, true, 30), (57, true, 60), (58, true, 20), (59, true, 10), (60, true, 60), (61, true, 40), (62, true, 50), (63, true, 60), (65, true, 6), (66, true, 6), (68, true, 6), (69, true, 6), (71, true, 220), (74, true, 6), (79, true, 220), (82, true, 110), (84, true, 220), (85, true, 60), (86, true, 50), (87, true, 6), (88, true, 6), (89, true, 6), (91, true, 6), (93, true, 6), (95, true, 6), (96, true, 49), (97, true, 60), (100, true, 60), (101, true, 60), (102, true, 60), (103, true, 60), (106, true, 60), (107, true, 60), (113, false, 1264)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse192_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf385 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse192)
    (cert := [(0, true, 20), (3, true, 5), (4, true, 20), (6, true, 20), (8, true, 20), (10, true, 10), (11, true, 5), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (17, true, 20), (18, true, 20), (22, true, 15), (23, true, 15), (25, true, 5), (26, true, 15), (28, true, 8), (30, true, 12), (32, true, 20), (34, true, 15), (37, true, 15), (39, true, 15), (41, true, 15), (42, true, 160), (43, true, 15), (44, true, 20), (46, true, 16), (47, true, 4), (48, true, 20), (50, true, 15), (52, true, 15), (54, true, 15), (55, true, 15), (57, true, 20), (59, true, 20), (64, true, 20), (65, true, 15), (67, true, 15), (68, true, 15), (69, true, 15), (70, true, 40), (72, true, 5), (73, true, 10), (75, true, 4), (76, true, 4), (77, true, 24), (78, true, 12), (80, true, 4), (81, true, 20), (83, true, 20), (84, true, 20), (85, true, 20), (87, true, 15), (88, true, 15), (90, true, 15), (92, true, 15), (93, true, 15), (94, true, 5), (95, true, 5), (97, true, 20), (98, true, 20), (99, true, 20), (100, true, 20), (101, true, 20), (103, true, 20), (106, true, 20), (107, true, 20), (114, false, 135), (115, false, 100), (116, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse192_subset r hr


end ProofLab.Erdos1011N41
