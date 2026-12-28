import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse171

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf342 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse171)
    (cert := [(0, true, 50), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 20), (10, true, 2), (11, true, 2), (13, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 6), (33, true, 50), (34, true, 112), (35, true, 48), (36, true, 18), (37, true, 18), (38, true, 2), (39, true, 18), (40, true, 2), (41, true, 2), (43, true, 4), (44, true, 4), (45, true, 4), (47, true, 26), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 6), (54, true, 2), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 6), (69, true, 8), (70, true, 2), (71, true, 8), (72, true, 4), (73, true, 8), (76, true, 4), (78, true, 2), (79, true, 2), (80, true, 6), (83, true, 2), (84, true, 2), (85, true, 6), (87, true, 2), (88, true, 6), (90, true, 6), (93, true, 1), (94, true, 1), (95, true, 48), (96, true, 2), (97, true, 50), (98, true, 2), (99, true, 2), (100, true, 162), (101, false, 18), (102, false, 26), (103, false, 48), (104, false, 18), (105, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse171_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf343 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse171)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 10), (12, true, 12), (14, true, 12), (15, true, 12), (18, true, 12), (19, true, 6), (20, true, 4), (21, true, 12), (22, true, 10), (23, true, 12), (24, true, 2), (25, true, 8), (30, true, 12), (32, true, 10), (33, true, 12), (34, true, 12), (42, true, 360), (43, true, 22), (44, true, 22), (46, true, 22), (53, true, 22), (54, true, 6), (55, true, 12), (56, true, 4), (57, true, 2), (58, true, 12), (59, true, 8), (60, true, 10), (61, true, 12), (66, true, 12), (68, true, 10), (69, true, 44), (71, true, 44), (72, true, 22), (74, true, 44), (75, true, 12), (77, true, 10), (81, true, 2), (82, true, 20), (86, true, 22), (89, true, 22), (91, true, 2), (92, true, 20), (94, true, 11), (97, true, 12), (98, true, 12), (99, true, 12), (100, true, 24), (105, false, 360)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse171_subset r hr


end ProofLab.Erdos1011N41
