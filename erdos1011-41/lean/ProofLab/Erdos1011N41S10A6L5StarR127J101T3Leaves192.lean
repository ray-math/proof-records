import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse192

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf384 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse192)
    (cert := [(0, true, 66), (1, true, 16), (2, true, 16), (4, true, 16), (7, true, 16), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 10), (16, true, 10), (18, true, 16), (19, true, 16), (21, true, 16), (23, true, 8), (24, true, 2), (27, true, 10), (28, true, 8), (29, true, 2), (30, true, 6), (31, true, 4), (32, true, 16), (33, true, 4), (34, true, 6), (36, true, 66), (37, true, 66), (38, true, 50), (39, true, 48), (40, true, 230), (41, true, 10), (43, true, 16), (44, true, 16), (45, true, 32), (47, true, 16), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 26), (54, true, 16), (55, true, 16), (57, true, 16), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 26), (65, true, 32), (66, true, 10), (68, true, 16), (69, true, 16), (71, true, 16), (72, true, 32), (75, true, 10), (76, true, 10), (78, true, 26), (79, true, 10), (80, true, 10), (81, true, 26), (82, true, 10), (83, true, 26), (84, true, 26), (85, true, 5), (86, true, 3), (87, true, 66), (89, true, 50), (90, true, 16), (91, true, 16), (92, true, 132), (94, true, 16), (95, false, 50), (98, false, 16), (99, false, 230), (100, true, 48), (101, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse192_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf385 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse192)
    (cert := [(0, true, 124), (1, true, 14), (2, true, 14), (3, true, 14), (5, true, 14), (6, true, 90), (8, true, 14), (9, true, 10), (10, true, 4), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 4), (17, true, 4), (18, true, 14), (20, true, 14), (22, true, 14), (25, true, 4), (26, true, 2), (27, true, 2), (29, true, 4), (30, true, 4), (32, true, 14), (35, true, 4), (36, true, 124), (37, true, 124), (38, true, 110), (40, true, 134), (41, true, 4), (42, true, 80), (44, true, 14), (46, true, 14), (47, true, 14), (48, true, 66), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 18), (54, true, 14), (56, true, 14), (58, true, 14), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 18), (64, true, 28), (66, true, 4), (67, true, 14), (68, true, 14), (70, true, 14), (73, true, 14), (74, true, 14), (75, true, 4), (77, true, 4), (78, true, 18), (79, true, 4), (80, true, 4), (81, true, 18), (82, true, 4), (83, true, 18), (84, true, 18), (85, true, 2), (86, true, 5), (87, true, 110), (88, true, 14), (89, true, 124), (90, true, 14), (91, true, 14), (92, true, 248), (94, true, 80), (95, false, 110), (98, false, 14), (99, false, 134), (102, false, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse192_subset r hr


end ProofLab.Erdos1011N41
