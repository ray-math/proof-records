import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse385

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf770 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse385)
    (cert := [(2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (9, true, 126), (10, true, 18), (11, true, 108), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 126), (17, true, 126), (18, true, 90), (19, true, 36), (20, true, 72), (21, true, 54), (22, true, 198), (23, true, 1062), (24, true, 396), (26, true, 198), (27, true, 126), (28, true, 198), (29, true, 66), (30, true, 132), (32, true, 198), (33, true, 198), (34, true, 198), (35, true, 126), (36, true, 126), (37, true, 18), (38, true, 108), (39, true, 126), (40, true, 88), (41, true, 110), (42, true, 88), (43, true, 110), (44, true, 198), (45, true, 126), (46, true, 126), (47, true, 126), (48, true, 126), (49, true, 22), (50, true, 132), (51, true, 220), (52, true, 22), (53, true, 126), (54, true, 154), (55, true, 22), (56, true, 220), (57, true, 22), (58, true, 220), (61, true, 396), (62, true, 198), (63, true, 126), (64, true, 126), (65, true, 54), (66, true, 72), (69, true, 126), (70, true, 54), (71, true, 72), (73, true, 27), (74, true, 72), (75, true, 198), (76, true, 198), (77, true, 198), (78, true, 198), (80, true, 198), (82, true, 396), (83, false, 1062), (85, false, 396), (86, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse385_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf771 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse385)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 4), (9, true, 12), (11, true, 10), (12, true, 6), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 16), (17, true, 16), (18, true, 12), (19, true, 4), (20, true, 10), (21, true, 6), (22, true, 22), (23, true, 138), (25, true, 66), (27, true, 16), (28, true, 22), (30, true, 22), (31, true, 44), (33, true, 22), (34, true, 22), (35, true, 16), (36, true, 16), (38, true, 16), (39, true, 16), (40, true, 22), (43, true, 22), (44, true, 22), (45, true, 16), (46, true, 16), (47, true, 16), (48, true, 16), (52, true, 44), (53, true, 16), (54, true, 22), (56, true, 22), (59, true, 22), (60, true, 44), (62, true, 22), (63, true, 16), (64, true, 16), (65, true, 2), (66, true, 6), (67, true, 2), (68, true, 6), (69, true, 16), (72, true, 16), (73, true, 5), (74, true, 6), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 22), (80, true, 22), (82, true, 44), (83, false, 138), (85, true, 66), (86, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse385_subset r hr


end ProofLab.Erdos1011N41
