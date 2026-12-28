import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse215

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf430 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse215)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (9, true, 6), (10, true, 6), (12, true, 22), (13, true, 22), (15, true, 22), (16, true, 6), (18, true, 6), (21, true, 6), (22, true, 6), (23, true, 16), (24, true, 10), (26, true, 2), (27, true, 88), (28, true, 178), (29, true, 22), (31, true, 6), (32, true, 22), (35, true, 22), (36, true, 66), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 28), (43, true, 22), (45, true, 22), (46, true, 22), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 22), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 22), (55, true, 200), (56, true, 22), (57, true, 28), (60, true, 22), (61, true, 22), (62, true, 6), (64, true, 22), (66, true, 22), (67, true, 22), (68, true, 44), (71, true, 22), (72, true, 6), (74, true, 6), (75, true, 28), (76, true, 6), (78, true, 6), (79, true, 28), (80, true, 6), (82, true, 28), (83, true, 22), (84, true, 4), (85, true, 2), (86, true, 6), (87, true, 5), (89, true, 200), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (95, false, 178), (98, false, 6), (99, true, 326), (100, true, 88), (101, true, 22), (102, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse215_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf431 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse215)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 1), (14, true, 1), (15, true, 1), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (25, true, 4), (28, true, 38), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 1), (33, true, 16), (34, true, 1), (37, true, 1), (38, true, 18), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 4), (43, true, 1), (44, true, 1), (46, true, 1), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 18), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 40), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 1), (62, true, 2), (63, true, 1), (65, true, 2), (69, true, 1), (70, true, 2), (72, true, 2), (73, true, 2), (75, true, 4), (76, true, 2), (77, true, 2), (79, true, 4), (81, true, 2), (82, true, 4), (83, true, 4), (88, true, 1), (89, true, 40), (90, true, 2), (91, true, 2), (92, true, 2), (95, false, 38), (98, false, 2), (99, true, 66), (101, true, 4), (102, true, 18), (105, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse215_subset r hr


end ProofLab.Erdos1011N41
