import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse361

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf722 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse361)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (7, true, 22), (8, true, 22), (10, true, 22), (11, true, 22), (14, true, 6), (15, true, 10), (17, true, 10), (19, true, 6), (20, true, 22), (22, true, 22), (24, true, 22), (25, true, 12), (26, true, 4), (28, true, 12), (29, true, 4), (31, true, 16), (32, true, 14), (33, true, 2), (34, true, 44), (35, true, 110), (37, true, 22), (39, true, 160), (40, true, 22), (41, true, 16), (42, true, 22), (43, true, 22), (46, true, 22), (47, true, 22), (49, true, 16), (50, true, 16), (51, true, 16), (52, true, 16), (54, true, 22), (56, true, 22), (57, true, 22), (58, true, 16), (60, true, 16), (61, true, 16), (62, true, 16), (64, true, 44), (67, true, 8), (68, true, 8), (69, true, 22), (70, true, 22), (71, true, 22), (73, true, 22), (74, true, 22), (75, true, 22), (77, true, 16), (78, true, 16), (80, true, 10), (81, true, 6), (82, true, 16), (84, true, 16), (85, true, 5), (86, true, 6), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (93, true, 44), (96, true, 22), (97, false, 160), (98, true, 22), (101, false, 22), (102, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse361_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf723 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse361)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (18, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (30, true, 2), (32, true, 2), (34, true, 10), (36, true, 2), (37, true, 2), (38, true, 12), (39, true, 20), (40, true, 2), (41, true, 2), (42, true, 8), (44, true, 2), (45, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (70, true, 4), (72, true, 2), (74, true, 4), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (83, true, 2), (84, true, 2), (85, true, 1), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (93, true, 10), (96, true, 2), (97, false, 20), (98, true, 2), (101, false, 8), (102, true, 2), (104, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse361_subset r hr


end ProofLab.Erdos1011N41
