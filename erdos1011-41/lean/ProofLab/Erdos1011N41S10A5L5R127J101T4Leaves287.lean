import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse287

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf574 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse287)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 36), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 54), (11, true, 28), (13, true, 26), (14, true, 44), (15, true, 10), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 54), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 54), (25, true, 54), (26, true, 306), (27, true, 414), (28, true, 234), (31, true, 216), (32, true, 36), (33, true, 54), (34, true, 16), (35, true, 38), (36, true, 10), (37, true, 44), (39, true, 54), (40, true, 18), (42, true, 54), (43, true, 54), (45, true, 54), (47, true, 54), (48, true, 44), (49, true, 6), (50, true, 4), (51, true, 20), (52, true, 34), (55, true, 54), (56, true, 198), (57, true, 54), (58, true, 54), (59, true, 54), (61, true, 54), (62, true, 108), (63, true, 54), (67, true, 108), (68, true, 26), (69, true, 44), (70, true, 14), (72, true, 22), (74, true, 108), (75, true, 18), (76, true, 36), (77, true, 54), (78, true, 54), (79, true, 54), (81, true, 54), (82, true, 54), (83, true, 27), (84, true, 18), (85, true, 18), (86, true, 18), (87, true, 18), (89, false, 306), (90, false, 414), (91, true, 216), (97, false, 36), (98, true, 18), (99, false, 198), (100, false, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse287_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf575 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse287)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 36), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 54), (11, true, 20), (12, true, 22), (13, true, 12), (14, true, 22), (15, true, 22), (16, true, 10), (17, true, 54), (20, true, 54), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 54), (25, true, 54), (26, true, 36), (27, true, 468), (29, true, 162), (30, true, 36), (32, true, 252), (33, true, 54), (34, true, 2), (35, true, 52), (37, true, 54), (38, true, 144), (40, true, 18), (41, true, 216), (42, true, 54), (44, true, 54), (46, true, 54), (47, true, 54), (49, true, 6), (50, true, 48), (53, true, 54), (54, true, 18), (55, true, 36), (56, true, 198), (57, true, 54), (58, true, 54), (60, true, 54), (61, true, 54), (62, true, 108), (64, true, 54), (65, true, 22), (66, true, 86), (68, true, 4), (69, true, 22), (71, true, 26), (72, true, 10), (73, true, 108), (75, true, 54), (77, true, 54), (78, true, 54), (80, true, 54), (81, true, 54), (82, true, 54), (83, true, 27), (84, true, 18), (85, true, 18), (86, true, 18), (87, true, 18), (89, false, 36), (90, false, 468), (97, false, 252), (98, true, 234), (99, false, 198), (100, true, 162), (101, false, 36), (102, false, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse287_subset r hr


end ProofLab.Erdos1011N41
