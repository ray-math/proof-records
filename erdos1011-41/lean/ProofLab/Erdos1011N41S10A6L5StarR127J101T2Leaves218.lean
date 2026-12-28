import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse218

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf436 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse218)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (7, true, 22), (9, true, 22), (10, true, 22), (12, true, 6), (13, true, 6), (15, true, 22), (17, true, 22), (19, true, 22), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 4), (25, true, 16), (26, true, 8), (27, true, 22), (29, true, 178), (31, true, 6), (32, true, 22), (35, true, 22), (36, true, 22), (38, true, 22), (39, true, 22), (40, true, 66), (41, true, 22), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 28), (47, true, 22), (49, true, 22), (50, true, 66), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 22), (56, true, 22), (57, true, 22), (59, true, 22), (60, true, 200), (61, true, 28), (62, true, 22), (63, true, 22), (65, true, 6), (67, true, 22), (68, true, 22), (70, true, 22), (71, true, 44), (74, true, 22), (75, true, 6), (76, true, 2), (77, true, 4), (78, true, 28), (79, true, 6), (80, true, 6), (81, true, 28), (82, true, 6), (83, true, 28), (84, true, 6), (85, true, 22), (86, true, 3), (87, true, 8), (88, true, 178), (89, true, 22), (90, true, 22), (91, true, 22), (94, false, 178), (96, true, 22), (97, false, 6), (98, true, 282), (102, true, 132), (103, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse218_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf437 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse218)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (16, true, 2), (18, true, 2), (25, true, 2), (28, true, 2), (29, true, 8), (30, true, 14), (33, true, 2), (34, true, 12), (37, true, 2), (38, true, 2), (41, true, 8), (45, true, 2), (46, true, 2), (48, true, 2), (51, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 10), (61, true, 2), (62, true, 2), (64, true, 2), (66, true, 4), (69, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (78, true, 2), (81, true, 2), (83, true, 2), (85, true, 2), (87, true, 1), (88, true, 10), (89, true, 2), (91, true, 2), (92, true, 2), (94, false, 8), (98, true, 20), (99, true, 2), (100, true, 14), (102, true, 10), (104, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse218_subset r hr


end ProofLab.Erdos1011N41
