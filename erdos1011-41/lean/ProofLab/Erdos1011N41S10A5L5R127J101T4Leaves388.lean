import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse388

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf776 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse388)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 2), (17, true, 2), (20, true, 2), (21, true, 2), (22, true, 16), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 8), (29, true, 2), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (40, true, 2), (41, true, 2), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 1), (52, true, 2), (53, true, 2), (54, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (61, true, 2), (62, true, 2), (65, true, 2), (66, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (75, true, 6), (76, false, 16), (77, true, 6), (79, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse388_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf777 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse388)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 14), (8, true, 2), (9, true, 12), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 14), (15, true, 14), (16, true, 10), (17, true, 4), (18, true, 8), (19, true, 6), (21, true, 22), (22, true, 118), (23, true, 22), (24, true, 22), (25, true, 22), (27, true, 22), (28, true, 14), (30, true, 11), (31, true, 11), (32, true, 11), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 14), (37, true, 14), (38, true, 2), (39, true, 12), (41, true, 14), (42, true, 11), (43, true, 11), (44, true, 11), (45, true, 14), (46, true, 14), (47, true, 14), (49, true, 14), (50, true, 22), (51, true, 11), (52, true, 14), (53, true, 22), (54, true, 11), (55, true, 11), (56, true, 22), (57, true, 14), (58, true, 14), (59, true, 6), (60, true, 8), (62, true, 14), (63, true, 6), (64, true, 8), (66, true, 3), (67, true, 8), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (73, true, 22), (75, true, 66), (76, false, 118), (77, true, 66), (79, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse388_subset r hr


end ProofLab.Erdos1011N41
