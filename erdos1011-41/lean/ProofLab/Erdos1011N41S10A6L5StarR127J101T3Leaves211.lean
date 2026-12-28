import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse211

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf422 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse211)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (23, true, 2), (24, true, 8), (25, true, 8), (26, true, 6), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 12), (33, true, 2), (35, true, 2), (37, true, 2), (43, true, 2), (46, true, 2), (47, true, 10), (50, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 4), (63, true, 4), (65, true, 2), (69, true, 4), (70, true, 2), (73, true, 2), (77, true, 2), (80, true, 2), (82, true, 2), (83, true, 1), (85, true, 6), (87, true, 8), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 16), (93, true, 2), (94, false, 6), (95, true, 2), (96, true, 12), (97, true, 2), (98, true, 6), (101, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse211_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf423 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse211)
    (cert := [(0, true, 22), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (16, true, 1), (17, true, 1), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 4), (24, true, 60), (26, true, 20), (27, true, 2), (28, true, 2), (29, true, 1), (30, true, 38), (31, true, 1), (34, true, 1), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 22), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 4), (45, true, 1), (48, true, 1), (49, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (56, true, 2), (57, true, 1), (58, true, 1), (59, true, 39), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (71, true, 2), (72, true, 2), (74, true, 4), (75, true, 2), (76, true, 2), (78, true, 4), (79, true, 2), (80, true, 4), (81, true, 4), (84, true, 1), (85, true, 20), (86, true, 2), (87, true, 22), (89, true, 2), (91, true, 60), (93, true, 24), (94, false, 20), (95, true, 4), (97, true, 2), (98, true, 42), (102, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse211_subset r hr


end ProofLab.Erdos1011N41
