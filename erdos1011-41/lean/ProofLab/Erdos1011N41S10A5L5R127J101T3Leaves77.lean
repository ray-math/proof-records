import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse77

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf154 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse77)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (6, true, 72), (9, true, 72), (10, true, 72), (13, true, 54), (14, true, 18), (15, true, 36), (16, true, 72), (17, true, 126), (18, true, 126), (22, true, 126), (23, true, 72), (24, true, 54), (26, true, 18), (27, true, 36), (28, true, 72), (29, true, 126), (30, true, 126), (31, true, 126), (32, true, 72), (34, true, 414), (35, true, 126), (37, true, 126), (38, true, 60), (39, true, 66), (41, true, 126), (42, true, 126), (43, true, 54), (45, true, 72), (46, true, 126), (47, true, 126), (48, true, 26), (49, true, 100), (50, true, 80), (51, true, 46), (52, true, 18), (53, true, 108), (55, true, 126), (56, true, 126), (58, true, 126), (59, true, 126), (61, true, 120), (62, true, 112), (63, true, 20), (65, true, 54), (66, true, 72), (67, true, 86), (68, true, 20), (70, true, 146), (71, true, 74), (72, true, 146), (73, true, 20), (74, true, 34), (77, true, 252), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 126), (84, true, 126), (86, true, 63), (89, true, 72), (90, true, 72), (91, true, 72), (92, true, 72), (93, false, 1062), (95, true, 72), (96, true, 72), (97, false, 54), (98, false, 936), (99, true, 72), (100, false, 414)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse77_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf155 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse77)
    (cert := [(2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (11, true, 18), (12, true, 18), (15, true, 18), (17, true, 18), (18, true, 6), (19, true, 8), (20, true, 4), (21, true, 18), (23, true, 2), (25, true, 16), (26, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 126), (35, true, 18), (36, true, 18), (39, true, 18), (40, true, 18), (42, true, 18), (44, true, 18), (46, true, 18), (47, true, 18), (48, true, 12), (49, true, 6), (50, true, 18), (52, true, 4), (54, true, 14), (55, true, 18), (56, true, 18), (57, true, 18), (59, true, 18), (60, true, 14), (62, true, 2), (63, true, 20), (64, true, 18), (69, true, 36), (75, true, 18), (76, true, 16), (77, true, 20), (78, true, 2), (79, true, 20), (80, true, 18), (81, true, 18), (82, true, 18), (83, true, 18), (85, true, 18), (86, true, 9), (87, true, 18), (88, true, 18), (89, true, 18), (90, true, 18), (91, true, 18), (92, true, 18), (93, false, 144), (95, true, 18), (96, true, 18), (97, false, 36), (98, false, 144), (99, true, 18), (101, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse77_subset r hr


end ProofLab.Erdos1011N41
