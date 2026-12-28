import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse189

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf378 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse189)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 18), (10, true, 14), (11, true, 4), (13, true, 22), (14, true, 22), (16, true, 22), (18, true, 18), (19, true, 8), (21, true, 10), (22, true, 4), (23, true, 14), (24, true, 16), (25, true, 2), (26, true, 22), (27, true, 158), (30, true, 18), (32, true, 22), (35, true, 22), (36, true, 22), (37, true, 18), (39, true, 18), (41, true, 18), (43, true, 4), (44, true, 10), (45, true, 4), (47, true, 22), (48, true, 22), (49, true, 22), (50, true, 18), (52, true, 18), (54, true, 18), (56, true, 18), (57, true, 22), (58, true, 22), (60, true, 18), (62, true, 22), (63, true, 22), (65, true, 22), (66, true, 44), (68, true, 22), (70, true, 18), (72, true, 6), (74, true, 12), (77, true, 18), (79, true, 18), (81, true, 18), (82, true, 7), (83, true, 4), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (88, true, 44), (90, true, 44), (91, false, 22), (93, true, 44), (94, true, 44), (95, true, 22), (96, true, 44), (98, false, 88), (99, false, 22), (100, false, 158)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse189_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf379 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse189)
    (cert := [(1, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (9, true, 16), (10, true, 10), (11, true, 6), (12, true, 22), (15, true, 22), (17, true, 22), (18, true, 16), (20, true, 16), (22, true, 8), (23, true, 8), (24, true, 6), (25, true, 10), (26, true, 22), (28, true, 22), (29, true, 138), (31, true, 16), (33, true, 22), (34, true, 22), (36, true, 22), (38, true, 16), (40, true, 16), (42, true, 16), (43, true, 16), (46, true, 22), (48, true, 22), (49, true, 22), (51, true, 16), (53, true, 16), (55, true, 16), (56, true, 16), (58, true, 22), (59, true, 22), (61, true, 16), (63, true, 22), (64, true, 22), (65, true, 22), (66, true, 44), (67, true, 22), (69, true, 10), (71, true, 6), (73, true, 16), (75, true, 4), (76, true, 12), (78, true, 16), (80, true, 10), (81, true, 6), (82, true, 5), (83, true, 6), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (88, true, 44), (89, true, 22), (90, true, 44), (91, false, 44), (93, true, 44), (94, true, 44), (95, true, 44), (96, true, 22), (98, false, 66), (99, false, 22), (100, true, 22), (101, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse189_subset r hr


end ProofLab.Erdos1011N41
