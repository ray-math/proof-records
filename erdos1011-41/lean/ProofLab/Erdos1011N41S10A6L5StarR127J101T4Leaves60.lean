import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse60

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf120 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse60)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 6), (11, true, 6), (12, true, 24), (14, true, 4), (15, true, 20), (17, true, 24), (20, true, 6), (21, true, 6), (25, true, 6), (26, true, 6), (28, true, 6), (29, true, 6), (30, true, 12), (31, true, 6), (32, true, 198), (33, true, 6), (34, true, 4), (35, true, 20), (36, true, 16), (38, true, 8), (39, true, 24), (41, true, 6), (42, true, 6), (43, true, 6), (45, true, 6), (46, true, 30), (47, true, 24), (48, true, 24), (50, true, 12), (51, true, 12), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 30), (58, true, 28), (60, true, 20), (61, true, 6), (62, true, 8), (64, true, 4), (65, true, 28), (67, true, 8), (68, true, 16), (69, true, 28), (70, true, 4), (71, true, 8), (72, true, 48), (74, true, 12), (75, true, 12), (76, true, 6), (78, true, 6), (79, true, 30), (81, true, 12), (82, true, 210), (84, true, 6), (85, true, 6), (86, true, 30), (88, true, 6), (89, true, 30), (90, true, 3), (92, true, 9), (93, true, 12), (94, true, 12), (95, true, 210), (96, true, 12), (98, false, 30), (101, false, 198), (105, true, 222), (107, true, 12), (108, true, 12), (109, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse60_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf121 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse60)
    (cert := [(1, true, 36), (2, true, 36), (4, true, 36), (5, true, 36), (7, true, 36), (9, true, 21), (10, true, 3), (11, true, 18), (12, true, 16), (13, true, 20), (15, true, 16), (16, true, 20), (18, true, 36), (19, true, 21), (22, true, 21), (23, true, 12), (24, true, 9), (26, true, 21), (27, true, 6), (29, true, 15), (30, true, 36), (32, true, 459), (33, true, 21), (35, true, 36), (37, true, 36), (40, true, 36), (41, true, 21), (42, true, 21), (44, true, 21), (45, true, 21), (46, true, 57), (47, true, 36), (49, true, 36), (50, true, 36), (52, true, 21), (53, true, 21), (54, true, 21), (55, true, 21), (56, true, 57), (57, true, 24), (58, true, 40), (59, true, 4), (60, true, 4), (61, true, 21), (62, true, 40), (63, true, 24), (64, true, 4), (66, true, 4), (68, true, 4), (69, true, 40), (73, true, 72), (74, true, 36), (76, true, 3), (77, true, 18), (78, true, 21), (79, true, 57), (80, true, 36), (82, true, 495), (83, true, 9), (84, true, 12), (85, true, 21), (86, true, 57), (87, true, 6), (88, true, 15), (89, true, 57), (90, true, 3), (91, true, 15), (93, true, 36), (94, true, 36), (95, true, 495), (96, true, 36), (97, true, 36), (98, false, 57), (101, false, 459), (105, true, 531), (107, true, 36), (108, true, 36), (109, true, 36), (110, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse60_subset r hr


end ProofLab.Erdos1011N41
