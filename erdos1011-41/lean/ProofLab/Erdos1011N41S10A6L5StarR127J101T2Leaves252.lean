import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse252

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf504 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse252)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (17, true, 1), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (25, true, 4), (27, true, 38), (28, true, 16), (30, true, 2), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 2), (36, true, 2), (38, true, 2), (39, true, 4), (41, true, 1), (42, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 14), (48, true, 2), (49, true, 4), (50, true, 2), (51, true, 1), (53, true, 2), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (68, true, 2), (69, true, 4), (70, true, 2), (71, true, 16), (72, true, 16), (73, true, 2), (74, true, 16), (75, true, 54), (76, true, 2), (77, true, 2), (78, true, 16), (79, true, 2), (80, true, 4), (81, true, 2), (83, true, 4), (85, true, 4), (86, true, 1), (87, true, 14), (88, true, 14), (89, true, 2), (90, true, 40), (91, true, 16), (92, true, 2), (95, false, 38), (97, true, 16), (98, false, 2), (99, false, 16), (100, false, 2), (101, true, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse252_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf505 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse252)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (18, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 4), (27, true, 38), (29, true, 56), (30, true, 2), (31, true, 1), (33, true, 1), (34, true, 1), (35, true, 2), (36, true, 2), (37, true, 16), (38, true, 2), (39, true, 4), (40, true, 1), (42, true, 1), (43, true, 1), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 4), (50, true, 1), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 1), (57, true, 1), (58, true, 2), (59, true, 18), (60, true, 2), (61, true, 18), (62, true, 18), (63, true, 2), (64, true, 18), (65, true, 2), (66, true, 18), (67, true, 2), (68, true, 2), (69, true, 4), (73, true, 2), (79, true, 2), (80, true, 4), (82, true, 2), (84, true, 4), (85, true, 4), (86, true, 1), (87, true, 16), (88, true, 18), (89, true, 2), (90, true, 38), (91, true, 18), (95, false, 38), (97, true, 56), (98, false, 18), (99, false, 2), (100, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse252_subset r hr


end ProofLab.Erdos1011N41
