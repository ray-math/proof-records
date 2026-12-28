import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse365

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf730 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse365)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (19, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (27, true, 12), (28, true, 20), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 12), (34, true, 1), (35, true, 10), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (59, true, 2), (61, true, 1), (64, true, 1), (65, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (71, true, 2), (72, true, 2), (75, true, 1), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (86, true, 12), (87, false, 20), (88, true, 2), (91, true, 16), (92, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse365_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf731 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse365)
    (cert := [(0, true, 154), (1, true, 154), (2, true, 154), (3, true, 132), (5, true, 154), (6, true, 22), (8, true, 154), (9, true, 154), (11, true, 84), (12, true, 14), (13, true, 70), (14, true, 88), (15, true, 88), (16, true, 44), (17, true, 44), (18, true, 28), (19, true, 56), (20, true, 70), (22, true, 14), (23, true, 84), (25, true, 14), (26, true, 70), (27, true, 154), (28, true, 840), (29, true, 154), (30, true, 84), (31, true, 154), (32, true, 154), (34, true, 88), (36, true, 154), (37, true, 154), (38, true, 44), (39, true, 44), (40, true, 88), (41, true, 84), (43, true, 84), (44, true, 84), (45, true, 84), (46, true, 88), (47, true, 88), (48, true, 88), (49, true, 84), (50, true, 84), (51, true, 84), (52, true, 84), (53, true, 66), (54, true, 66), (55, true, 44), (56, true, 66), (58, true, 84), (59, true, 154), (60, true, 22), (61, true, 66), (62, true, 22), (63, true, 22), (64, true, 66), (65, true, 154), (66, true, 22), (67, true, 84), (68, true, 84), (69, true, 84), (70, true, 14), (71, true, 70), (72, true, 84), (73, true, 7), (74, true, 4), (76, true, 66), (77, true, 154), (78, true, 154), (79, true, 154), (80, true, 154), (81, true, 154), (86, true, 154), (87, false, 840), (88, true, 154), (91, true, 308), (92, true, 308)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse365_subset r hr


end ProofLab.Erdos1011N41
