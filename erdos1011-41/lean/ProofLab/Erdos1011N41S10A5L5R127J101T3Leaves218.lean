import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse218

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf436 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse218)
    (cert := [(0, true, 120), (2, true, 17), (3, true, 120), (4, true, 37), (5, true, 83), (6, true, 120), (8, true, 83), (9, true, 120), (10, true, 120), (11, true, 120), (12, true, 120), (14, true, 20), (15, true, 37), (17, true, 37), (18, true, 37), (19, true, 103), (21, true, 120), (22, true, 20), (23, true, 140), (24, true, 28), (25, true, 9), (27, true, 37), (28, true, 10), (30, true, 27), (31, true, 19), (32, true, 9), (33, true, 9), (34, true, 120), (35, true, 903), (39, true, 37), (41, true, 140), (42, true, 120), (43, true, 20), (44, true, 120), (45, true, 20), (47, true, 37), (48, true, 37), (50, true, 37), (53, true, 37), (56, true, 140), (58, true, 20), (59, true, 120), (60, true, 140), (61, true, 37), (63, true, 37), (65, true, 37), (66, true, 37), (67, true, 280), (69, true, 37), (72, true, 80), (73, true, 120), (74, true, 80), (76, true, 140), (78, true, 280), (79, true, 140), (80, true, 37), (81, true, 37), (82, true, 36), (83, true, 1), (85, true, 37), (86, true, 37), (88, true, 37), (89, true, 33), (90, true, 120), (91, true, 120), (92, true, 83), (93, true, 120), (94, true, 120), (95, true, 120), (96, true, 120), (97, false, 20), (98, true, 120), (99, true, 120), (100, false, 440), (101, true, 120), (104, false, 903)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse218_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf437 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse218)
    (cert := [(0, true, 42), (1, true, 42), (3, true, 42), (4, true, 42), (7, true, 42), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 42), (15, true, 32), (16, true, 32), (20, true, 42), (21, true, 42), (23, true, 42), (24, true, 32), (26, true, 24), (27, true, 8), (29, true, 32), (31, true, 10), (32, true, 10), (33, true, 12), (34, true, 294), (36, true, 42), (37, true, 42), (38, true, 2), (39, true, 30), (40, true, 42), (42, true, 42), (45, true, 42), (46, true, 32), (49, true, 32), (50, true, 32), (51, true, 10), (52, true, 12), (54, true, 10), (55, true, 252), (57, true, 42), (59, true, 42), (60, true, 42), (61, true, 32), (62, true, 32), (64, true, 32), (66, true, 32), (68, true, 84), (69, true, 10), (70, true, 14), (71, true, 8), (75, true, 84), (77, true, 42), (78, true, 84), (79, true, 42), (80, true, 32), (81, true, 32), (83, true, 32), (84, true, 2), (85, true, 30), (86, true, 32), (87, true, 11), (88, true, 10), (90, true, 42), (93, true, 42), (94, true, 42), (95, true, 42), (96, true, 42), (97, false, 42), (98, true, 42), (99, true, 42), (100, false, 210), (101, true, 294), (102, true, 42), (103, false, 252), (104, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse218_subset r hr


end ProofLab.Erdos1011N41
