import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse202

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf404 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse202)
    (cert := [(0, true, 36), (1, true, 9), (4, true, 36), (5, true, 36), (6, true, 36), (9, true, 27), (11, true, 36), (12, true, 36), (13, true, 36), (14, true, 9), (15, true, 27), (16, true, 9), (19, true, 9), (20, true, 32), (21, true, 4), (23, true, 36), (25, true, 36), (26, true, 9), (28, true, 9), (30, true, 9), (32, true, 9), (34, true, 9), (35, true, 32), (36, true, 4), (38, true, 36), (39, true, 8), (40, true, 4), (41, true, 24), (43, true, 9), (44, true, 9), (46, true, 9), (47, true, 9), (48, true, 36), (49, true, 36), (50, true, 36), (51, true, 9), (52, true, 9), (54, true, 9), (55, true, 9), (56, true, 8), (57, true, 8), (59, true, 16), (60, true, 40), (62, true, 9), (65, true, 72), (69, true, 36), (70, true, 32), (71, true, 40), (74, true, 4), (75, true, 40), (77, true, 9), (78, true, 9), (79, true, 9), (81, true, 9), (83, true, 9), (84, true, 9), (85, true, 9), (86, true, 36), (87, true, 27), (88, true, 36), (89, true, 36), (90, true, 36), (91, true, 36), (92, false, 27), (94, true, 36), (95, true, 36), (102, true, 36), (104, true, 36), (105, false, 243)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse202_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf405 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse202)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 4), (8, true, 10), (10, true, 6), (11, true, 10), (13, true, 10), (14, true, 10), (17, true, 4), (18, true, 4), (20, true, 10), (22, true, 4), (23, true, 6), (24, true, 10), (26, true, 2), (27, true, 2), (29, true, 4), (31, true, 4), (32, true, 4), (33, true, 66), (34, true, 4), (36, true, 10), (37, true, 8), (38, true, 2), (41, true, 10), (42, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 4), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 4), (58, true, 20), (61, true, 4), (63, true, 2), (64, true, 6), (66, true, 4), (67, true, 12), (68, true, 10), (71, true, 10), (72, true, 8), (73, true, 2), (75, true, 10), (76, true, 4), (78, true, 4), (80, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 10), (87, true, 10), (88, true, 6), (89, true, 10), (91, true, 10), (94, true, 10), (95, true, 10), (102, true, 10), (103, true, 10), (106, false, 30), (107, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse202_subset r hr


end ProofLab.Erdos1011N41
