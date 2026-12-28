import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse134

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf268 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse134)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 4), (27, true, 38), (28, true, 22), (29, true, 2), (30, true, 2), (31, true, 20), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 6), (38, true, 2), (39, true, 40), (40, true, 20), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 4), (47, true, 2), (48, true, 2), (49, true, 4), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 4), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 2), (61, true, 4), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 4), (67, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (72, true, 4), (75, true, 4), (76, true, 1), (78, true, 2), (79, true, 38), (80, true, 2), (81, true, 2), (82, false, 38), (86, true, 24), (88, true, 62), (89, true, 6), (90, false, 6), (91, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse134_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf269 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse134)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 18), (10, true, 4), (11, true, 4), (12, true, 22), (13, true, 22), (14, true, 22), (16, true, 4), (18, true, 4), (20, true, 4), (22, true, 4), (24, true, 2), (25, true, 14), (26, true, 10), (27, true, 148), (29, true, 22), (30, true, 4), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 22), (37, true, 66), (38, true, 22), (39, true, 170), (41, true, 4), (42, true, 4), (44, true, 4), (45, true, 4), (46, true, 26), (47, true, 22), (48, true, 22), (49, true, 44), (50, true, 4), (51, true, 4), (53, true, 4), (54, true, 4), (55, true, 26), (56, true, 22), (57, true, 22), (58, true, 4), (59, true, 44), (60, true, 22), (61, true, 44), (62, true, 22), (64, true, 4), (65, true, 4), (66, true, 26), (68, true, 4), (69, true, 4), (70, true, 26), (71, true, 4), (73, true, 20), (74, true, 6), (75, true, 26), (76, true, 2), (77, true, 9), (78, true, 22), (79, true, 148), (80, true, 22), (81, true, 22), (82, false, 148), (86, true, 22), (88, true, 192), (89, true, 66), (90, false, 66), (91, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse134_subset r hr


end ProofLab.Erdos1011N41
