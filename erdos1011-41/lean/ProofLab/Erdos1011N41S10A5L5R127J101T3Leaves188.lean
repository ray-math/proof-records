import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse188

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf376 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse188)
    (cert := [(2, true, 18), (4, true, 18), (8, true, 18), (9, true, 18), (12, true, 18), (13, true, 18), (16, true, 6), (17, true, 6), (19, true, 18), (20, true, 12), (22, true, 6), (24, true, 18), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 18), (31, true, 18), (32, true, 6), (34, true, 18), (36, true, 8), (37, true, 10), (39, true, 18), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 2), (46, true, 16), (47, true, 8), (48, true, 10), (50, true, 18), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 20), (57, true, 2), (58, true, 14), (60, true, 6), (61, true, 12), (62, true, 20), (63, true, 4), (64, true, 2), (65, true, 20), (67, true, 36), (69, true, 18), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 3), (77, true, 18), (78, true, 18), (79, true, 18), (80, true, 18), (81, true, 18), (84, true, 18), (85, true, 18), (86, true, 18), (87, false, 54), (89, true, 18), (90, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse188_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf377 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse188)
    (cert := [(0, true, 6), (1, true, 12), (2, true, 12), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 12), (8, true, 6), (9, true, 12), (10, true, 6), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 10), (18, true, 10), (19, true, 12), (20, true, 2), (21, true, 12), (22, true, 8), (23, true, 6), (24, true, 12), (25, true, 4), (33, true, 2), (34, true, 12), (35, true, 8), (36, true, 10), (37, true, 12), (38, true, 6), (39, true, 12), (40, true, 4), (46, true, 22), (49, true, 22), (51, true, 22), (59, true, 44), (63, true, 44), (66, true, 22), (68, true, 44), (69, true, 22), (76, true, 11), (78, true, 12), (80, true, 12), (81, true, 12), (82, false, 10), (84, true, 12), (85, true, 12), (88, false, 232)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse188_subset r hr


end ProofLab.Erdos1011N41
