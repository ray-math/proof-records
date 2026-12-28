import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse145

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf290 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse145)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (9, true, 16), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (23, true, 2), (26, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 18), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 14), (43, true, 2), (46, true, 12), (47, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (54, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (67, true, 2), (69, true, 2), (70, true, 2), (72, true, 2), (74, true, 2), (75, true, 2), (77, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (85, true, 2), (86, true, 2), (87, true, 1), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (96, true, 2), (99, false, 12), (100, true, 2), (101, false, 14), (104, true, 2), (105, false, 18), (106, false, 2), (107, true, 10), (109, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse145_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf291 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse145)
    (cert := [(1, true, 60), (3, true, 60), (5, true, 48), (6, true, 60), (7, true, 60), (12, true, 60), (13, true, 24), (14, true, 60), (15, true, 60), (16, true, 50), (17, true, 48), (18, true, 12), (19, true, 36), (20, true, 30), (21, true, 60), (22, true, 20), (23, true, 50), (24, true, 60), (25, true, 10), (26, true, 60), (27, true, 40), (28, true, 48), (29, true, 48), (31, true, 48), (32, true, 48), (36, true, 48), (38, true, 30), (39, true, 60), (40, true, 20), (41, true, 10), (42, true, 60), (43, true, 40), (44, true, 50), (45, true, 60), (47, true, 48), (49, true, 48), (50, true, 48), (52, true, 48), (53, true, 1112), (55, true, 110), (57, true, 110), (58, true, 110), (59, true, 48), (60, true, 36), (61, true, 12), (62, true, 48), (63, true, 48), (65, true, 220), (66, true, 12), (67, true, 12), (68, true, 24), (71, true, 220), (73, true, 110), (76, true, 220), (77, true, 110), (78, true, 48), (80, true, 48), (81, true, 48), (83, true, 36), (84, true, 12), (86, true, 48), (88, true, 48), (89, true, 7), (90, true, 60), (93, true, 60), (94, true, 60), (95, true, 60), (96, true, 60), (97, false, 50), (99, false, 228), (100, true, 60), (101, false, 324), (110, false, 1112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse145_subset r hr


end ProofLab.Erdos1011N41
