import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse209

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf418 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse209)
    (cert := [(0, true, 30), (2, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (15, true, 6), (17, true, 6), (19, true, 6), (24, true, 6), (27, true, 30), (28, true, 24), (29, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (36, true, 6), (37, true, 6), (38, true, 26), (39, true, 20), (40, true, 6), (41, true, 26), (42, true, 6), (43, true, 30), (48, true, 6), (49, true, 2), (51, true, 4), (52, true, 6), (54, true, 6), (59, true, 6), (60, true, 20), (63, true, 6), (64, true, 2), (65, true, 4), (67, true, 6), (69, true, 12), (71, true, 6), (74, true, 6), (78, true, 6), (80, true, 6), (81, true, 6), (84, true, 3), (85, true, 24), (86, true, 6), (87, true, 30), (88, true, 6), (89, true, 6), (91, true, 30), (93, true, 36), (94, false, 24), (95, true, 84), (96, true, 6), (97, true, 6), (98, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse209_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf419 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse209)
    (cert := [(0, true, 220), (1, true, 26), (2, true, 26), (3, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 6), (14, true, 6), (15, true, 26), (16, true, 26), (18, true, 26), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 8), (25, true, 20), (26, true, 4), (27, true, 220), (28, true, 194), (29, true, 26), (30, true, 6), (31, true, 26), (35, true, 26), (36, true, 26), (37, true, 26), (40, true, 104), (42, true, 26), (43, true, 220), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 32), (50, true, 26), (52, true, 26), (53, true, 78), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 32), (61, true, 78), (62, true, 6), (63, true, 26), (64, true, 26), (66, true, 26), (68, true, 52), (70, true, 26), (72, true, 6), (73, true, 6), (74, true, 32), (75, true, 6), (76, true, 4), (77, true, 2), (78, true, 32), (79, true, 6), (80, true, 32), (81, true, 20), (82, true, 12), (83, true, 3), (84, true, 10), (85, true, 194), (87, true, 220), (88, true, 26), (89, true, 26), (90, true, 26), (91, true, 220), (93, true, 246), (94, false, 194), (95, true, 130), (97, true, 26), (98, true, 26), (99, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse209_subset r hr


end ProofLab.Erdos1011N41
