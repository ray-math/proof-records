import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse204

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf408 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse204)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (18, true, 1), (19, true, 1), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (27, true, 4), (28, true, 18), (30, true, 38), (31, true, 2), (33, true, 1), (35, true, 1), (37, true, 1), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 4), (45, true, 1), (46, true, 1), (49, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 16), (61, true, 4), (62, true, 1), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (75, true, 2), (76, true, 2), (77, true, 4), (79, true, 2), (80, true, 2), (81, true, 18), (82, true, 18), (83, true, 2), (84, true, 18), (85, true, 56), (86, true, 2), (87, true, 2), (88, true, 18), (89, true, 4), (91, true, 2), (92, true, 4), (94, true, 4), (98, true, 1), (100, true, 38), (101, true, 18), (102, true, 18), (103, true, 18), (105, false, 38), (107, true, 18), (108, false, 2), (109, false, 18), (110, true, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse204_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf409 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse204)
    (cert := [(0, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (25, true, 1), (26, true, 1), (28, true, 2), (29, true, 1), (30, true, 1), (32, true, 31), (34, true, 2), (36, true, 2), (38, true, 2), (43, true, 2), (44, true, 1), (45, true, 1), (47, true, 1), (48, true, 1), (50, true, 2), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 1), (64, true, 4), (68, true, 4), (69, true, 2), (73, true, 4), (74, true, 2), (78, true, 2), (90, true, 2), (93, true, 2), (95, true, 1), (96, true, 1), (97, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (105, false, 1), (107, true, 2), (109, true, 6), (110, false, 1), (114, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse204_subset r hr


end ProofLab.Erdos1011N41
