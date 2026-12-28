import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse275

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf550 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse275)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 26), (10, true, 26), (14, true, 42), (15, true, 42), (17, true, 42), (18, true, 26), (20, true, 26), (22, true, 26), (23, true, 26), (25, true, 42), (26, true, 252), (27, true, 42), (28, true, 42), (29, true, 26), (30, true, 42), (31, true, 210), (36, true, 42), (38, true, 42), (39, true, 26), (41, true, 8), (42, true, 18), (44, true, 26), (45, true, 26), (47, true, 42), (49, true, 42), (50, true, 42), (52, true, 26), (53, true, 6), (54, true, 6), (55, true, 14), (56, true, 10), (57, true, 16), (58, true, 10), (59, true, 16), (60, true, 42), (63, true, 42), (66, true, 26), (70, true, 84), (73, true, 42), (74, true, 84), (75, true, 42), (77, true, 26), (78, true, 26), (80, true, 8), (81, true, 16), (82, true, 2), (83, true, 26), (85, true, 26), (87, true, 5), (88, true, 16), (90, true, 42), (91, true, 42), (92, true, 42), (93, true, 42), (94, true, 42), (95, true, 42), (97, true, 42), (98, true, 42), (100, false, 210), (101, true, 42), (103, true, 42), (104, true, 42), (105, false, 210), (106, true, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse275_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf551 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse275)
    (cert := [(0, true, 18), (1, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (9, true, 6), (11, true, 6), (12, true, 16), (13, true, 2), (16, true, 18), (17, true, 18), (19, true, 6), (21, true, 6), (22, true, 6), (24, true, 6), (25, true, 18), (29, true, 6), (30, true, 18), (32, true, 18), (33, true, 18), (34, true, 16), (35, true, 2), (37, true, 18), (40, true, 6), (43, true, 6), (44, true, 6), (46, true, 6), (47, true, 18), (48, true, 18), (50, true, 18), (51, true, 6), (53, true, 6), (57, true, 6), (59, true, 6), (60, true, 4), (61, true, 2), (62, true, 10), (64, true, 20), (65, true, 6), (67, true, 4), (68, true, 2), (69, true, 10), (70, true, 20), (71, true, 2), (72, true, 20), (74, true, 36), (75, true, 18), (76, true, 6), (79, true, 6), (80, true, 6), (84, true, 6), (86, true, 6), (88, true, 6), (89, true, 3), (90, true, 18), (91, true, 18), (92, true, 18), (93, true, 18), (94, true, 18), (95, true, 18), (97, true, 18), (98, true, 18), (100, false, 72), (104, true, 18), (105, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse275_subset r hr


end ProofLab.Erdos1011N41
