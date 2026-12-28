import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse191

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf382 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse191)
    (cert := [(0, true, 6), (1, true, 20), (2, true, 20), (3, true, 20), (6, true, 20), (7, true, 20), (8, true, 14), (9, true, 20), (10, true, 20), (11, true, 20), (14, true, 20), (16, true, 6), (17, true, 6), (19, true, 40), (21, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (27, true, 2), (28, true, 4), (29, true, 6), (32, true, 6), (33, true, 6), (34, true, 20), (35, true, 177), (36, true, 20), (37, true, 160), (39, true, 6), (41, true, 157), (42, true, 40), (43, true, 40), (46, true, 6), (48, true, 6), (50, true, 4), (51, true, 2), (53, true, 6), (54, true, 20), (56, true, 20), (57, true, 20), (58, true, 20), (61, true, 40), (62, true, 2), (63, true, 4), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 63), (69, true, 17), (71, true, 6), (74, true, 80), (75, true, 40), (76, true, 80), (78, true, 20), (79, true, 20), (82, true, 6), (84, true, 6), (85, true, 2), (86, true, 4), (87, true, 6), (89, true, 2), (90, true, 4), (91, true, 6), (92, true, 14), (93, true, 20), (94, true, 14), (95, true, 20), (96, true, 20), (97, true, 20), (98, true, 20), (99, true, 20), (100, true, 177), (101, true, 20), (102, false, 197), (103, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse191_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf383 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse191)
    (cert := [(2, true, 228), (3, true, 228), (4, true, 228), (5, true, 228), (9, true, 228), (10, true, 228), (11, true, 228), (12, true, 156), (13, true, 228), (14, true, 190), (15, true, 72), (18, true, 72), (19, true, 228), (20, true, 190), (21, true, 228), (22, true, 114), (23, true, 76), (24, true, 228), (25, true, 38), (26, true, 152), (27, true, 72), (30, true, 72), (31, true, 60), (32, true, 12), (33, true, 72), (34, true, 228), (36, true, 228), (38, true, 72), (40, true, 4108), (42, true, 418), (44, true, 418), (45, true, 72), (47, true, 72), (49, true, 72), (52, true, 72), (54, true, 38), (55, true, 228), (56, true, 152), (57, true, 114), (58, true, 228), (59, true, 76), (60, true, 190), (61, true, 228), (62, true, 72), (64, true, 72), (66, true, 72), (67, true, 72), (69, true, 836), (70, true, 24), (72, true, 12), (73, true, 36), (74, true, 836), (75, true, 418), (77, true, 836), (78, true, 228), (80, true, 190), (81, true, 72), (83, true, 48), (84, true, 24), (85, true, 72), (88, true, 72), (89, true, 60), (90, true, 12), (91, true, 72), (92, true, 137), (93, true, 228), (94, true, 228), (97, true, 228), (98, true, 228), (99, true, 228), (101, true, 228), (102, false, 418), (104, false, 4108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse191_subset r hr


end ProofLab.Erdos1011N41
