import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse167

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf334 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse167)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (13, true, 2), (15, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 4), (31, true, 38), (34, true, 62), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (42, true, 24), (43, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (48, true, 22), (52, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 4), (59, true, 1), (61, true, 1), (62, true, 1), (64, true, 2), (65, true, 2), (66, true, 1), (67, true, 1), (69, true, 2), (70, true, 4), (71, true, 1), (73, true, 2), (74, true, 2), (75, true, 1), (76, true, 2), (78, true, 1), (79, true, 1), (80, true, 1), (82, true, 2), (83, true, 2), (84, true, 4), (85, true, 1), (86, true, 1), (87, true, 2), (88, true, 4), (89, true, 2), (91, true, 4), (93, true, 4), (94, true, 1), (96, true, 2), (97, true, 40), (98, true, 2), (99, true, 2), (101, false, 38), (103, true, 62), (104, true, 4), (105, true, 4), (106, true, 26), (107, true, 2), (108, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse167_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf335 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse167)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (17, true, 1), (20, true, 1), (21, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 4), (31, true, 38), (32, true, 2), (33, true, 2), (36, true, 24), (39, true, 2), (40, true, 2), (41, true, 2), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 1), (49, true, 2), (50, true, 40), (51, true, 24), (52, true, 2), (53, true, 22), (54, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (60, true, 1), (61, true, 1), (63, true, 1), (64, true, 2), (65, true, 2), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (72, true, 1), (74, true, 2), (76, true, 2), (77, true, 1), (78, true, 2), (80, true, 1), (81, true, 2), (83, true, 2), (84, true, 4), (86, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (92, true, 4), (93, true, 4), (94, true, 1), (95, true, 2), (97, true, 40), (98, true, 2), (99, true, 2), (100, true, 2), (101, false, 38), (103, true, 4), (104, true, 24), (106, true, 4), (107, true, 2), (108, true, 66), (109, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse167_subset r hr


end ProofLab.Erdos1011N41
