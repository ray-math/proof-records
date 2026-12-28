import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse366

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf732 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse366)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (10, true, 4), (11, true, 6), (12, true, 6), (15, true, 16), (16, true, 22), (19, true, 22), (21, true, 22), (24, true, 16), (25, true, 16), (26, true, 10), (27, true, 6), (29, true, 16), (30, true, 44), (31, true, 132), (33, true, 22), (35, true, 160), (37, true, 22), (39, true, 22), (40, true, 16), (41, true, 22), (42, true, 22), (44, true, 22), (46, true, 22), (47, true, 16), (49, true, 16), (50, true, 16), (51, true, 16), (53, true, 22), (55, true, 22), (58, true, 22), (59, true, 16), (60, true, 10), (61, true, 6), (62, true, 16), (63, true, 16), (64, true, 44), (66, true, 2), (67, true, 12), (68, true, 2), (69, true, 44), (70, true, 22), (72, true, 22), (74, true, 22), (75, true, 22), (78, true, 16), (79, true, 16), (80, true, 16), (81, true, 16), (84, true, 16), (85, true, 5), (86, true, 6), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (94, true, 44), (97, true, 22), (98, false, 160), (101, true, 44), (103, false, 22), (104, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse366_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf733 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse366)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (4, true, 8), (6, true, 8), (7, true, 8), (8, true, 6), (9, true, 14), (13, true, 4), (14, true, 8), (15, true, 2), (16, true, 8), (17, true, 6), (18, true, 8), (19, true, 4), (20, true, 2), (21, true, 8), (22, true, 6), (23, true, 14), (25, true, 14), (26, true, 14), (28, true, 6), (29, true, 8), (30, true, 98), (32, true, 2), (33, true, 8), (34, true, 60), (35, true, 132), (36, true, 8), (37, true, 8), (38, true, 6), (40, true, 14), (41, true, 90), (43, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 14), (50, true, 14), (51, true, 14), (52, true, 8), (53, true, 6), (54, true, 4), (55, true, 2), (56, true, 8), (57, true, 14), (59, true, 14), (60, true, 8), (61, true, 6), (62, true, 14), (63, true, 14), (65, true, 28), (66, true, 14), (69, true, 28), (71, true, 14), (73, true, 28), (76, true, 2), (77, true, 12), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 2), (82, true, 4), (83, true, 8), (84, true, 14), (85, true, 7), (87, true, 8), (88, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (94, true, 98), (97, true, 8), (98, false, 132), (99, true, 8), (101, true, 14), (103, false, 90), (104, true, 2), (105, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse366_subset r hr


end ProofLab.Erdos1011N41
