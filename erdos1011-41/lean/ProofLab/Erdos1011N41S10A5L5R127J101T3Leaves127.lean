import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse127

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf254 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse127)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 30), (7, true, 42), (8, true, 42), (9, true, 42), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 12), (14, true, 12), (15, true, 6), (16, true, 12), (17, true, 42), (18, true, 42), (19, true, 156), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 12), (25, true, 12), (26, true, 18), (27, true, 42), (28, true, 42), (31, true, 42), (32, true, 42), (34, true, 42), (35, true, 32), (36, true, 10), (37, true, 42), (38, true, 42), (40, true, 42), (42, true, 42), (43, true, 42), (44, true, 22), (45, true, 52), (46, true, 10), (47, true, 42), (50, true, 10), (51, true, 20), (52, true, 10), (53, true, 10), (54, true, 34), (55, true, 40), (56, true, 52), (57, true, 30), (58, true, 84), (59, true, 12), (60, true, 30), (61, true, 42), (62, true, 42), (64, true, 42), (66, true, 6), (67, true, 12), (68, true, 12), (69, true, 12), (70, true, 42), (71, true, 21), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 12), (76, true, 12), (79, false, 114), (80, false, 282), (81, false, 198), (83, false, 186), (84, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse127_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf255 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse127)
    (cert := [(0, true, 108), (1, true, 108), (2, true, 108), (3, true, 108), (4, true, 108), (5, true, 108), (6, true, 18), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 126), (12, true, 126), (13, true, 108), (16, true, 18), (17, true, 126), (18, true, 126), (20, true, 108), (21, true, 126), (22, true, 126), (23, true, 126), (24, true, 18), (25, true, 108), (27, true, 126), (29, true, 72), (30, true, 54), (31, true, 126), (32, true, 126), (33, true, 30), (34, true, 96), (35, true, 80), (36, true, 46), (37, true, 126), (38, true, 126), (39, true, 36), (41, true, 90), (42, true, 126), (43, true, 126), (44, true, 124), (45, true, 112), (46, true, 16), (48, true, 18), (49, true, 108), (50, true, 16), (51, true, 62), (52, true, 16), (53, true, 16), (54, true, 142), (55, true, 34), (56, true, 142), (57, true, 18), (58, true, 252), (59, true, 108), (60, true, 18), (61, true, 126), (62, true, 126), (63, true, 72), (65, true, 54), (66, true, 18), (68, true, 108), (70, true, 126), (71, true, 63), (72, true, 108), (73, true, 108), (74, true, 108), (75, true, 108), (76, true, 108), (79, false, 270), (80, false, 774), (81, false, 522), (82, true, 90), (83, false, 414), (84, true, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse127_subset r hr


end ProofLab.Erdos1011N41
