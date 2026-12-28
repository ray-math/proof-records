import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse107

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf214 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse107)
    (cert := [(0, true, 198), (1, true, 198), (5, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 162), (13, true, 162), (15, true, 198), (16, true, 132), (17, true, 66), (18, true, 198), (20, true, 162), (22, true, 162), (23, true, 162), (25, true, 162), (26, true, 198), (28, true, 90), (29, true, 72), (30, true, 198), (31, true, 88), (32, true, 110), (34, true, 198), (35, true, 126), (36, true, 36), (37, true, 162), (40, true, 36), (41, true, 126), (43, true, 162), (44, true, 22), (45, true, 176), (46, true, 88), (47, true, 110), (48, true, 198), (50, true, 18), (51, true, 36), (53, true, 108), (54, true, 162), (55, true, 162), (57, true, 162), (58, true, 220), (59, true, 22), (61, true, 154), (62, true, 72), (63, true, 54), (64, true, 36), (67, true, 132), (68, true, 220), (69, true, 44), (70, true, 22), (71, true, 220), (74, true, 396), (75, true, 198), (76, true, 126), (77, true, 36), (78, true, 162), (79, true, 162), (81, true, 162), (82, true, 162), (83, true, 63), (84, true, 36), (86, true, 198), (87, true, 198), (89, true, 198), (90, true, 198), (91, false, 1422), (92, true, 198), (93, true, 198), (97, true, 198), (98, false, 594), (100, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse107_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf215 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse107)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 6), (6, true, 10), (7, true, 10), (8, true, 4), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 6), (14, true, 10), (16, true, 8), (17, true, 2), (19, true, 10), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (27, true, 74), (29, true, 6), (30, true, 10), (31, true, 4), (32, true, 6), (33, true, 10), (35, true, 6), (37, true, 4), (38, true, 2), (39, true, 4), (40, true, 2), (42, true, 6), (44, true, 10), (46, true, 4), (47, true, 6), (49, true, 10), (52, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (60, true, 20), (65, true, 6), (66, true, 2), (67, true, 8), (68, true, 12), (69, true, 2), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 4), (81, true, 2), (82, true, 6), (83, true, 1), (84, true, 4), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 4), (89, true, 10), (90, true, 10), (91, false, 34), (92, true, 10), (93, true, 10), (99, false, 26), (100, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse107_subset r hr


end ProofLab.Erdos1011N41
