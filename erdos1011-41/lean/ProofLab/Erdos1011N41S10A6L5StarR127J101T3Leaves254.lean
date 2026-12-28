import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse254

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf508 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse254)
    (cert := [(0, true, 100), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (10, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (16, true, 2), (17, true, 4), (18, true, 6), (19, true, 2), (20, true, 4), (21, true, 10), (23, true, 10), (25, true, 10), (26, true, 10), (30, true, 20), (31, true, 110), (32, true, 100), (33, true, 10), (34, true, 10), (35, true, 220), (36, true, 10), (37, true, 10), (38, true, 2), (39, true, 4), (40, true, 10), (41, true, 110), (42, true, 225), (43, true, 6), (44, true, 5), (45, true, 10), (46, true, 10), (47, true, 210), (51, true, 10), (53, true, 10), (54, true, 10), (56, true, 20), (57, true, 6), (59, true, 6), (60, true, 6), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 20), (67, true, 6), (68, true, 10), (69, true, 10), (70, true, 4), (71, true, 10), (72, true, 2), (73, true, 2), (74, true, 1), (75, true, 15), (76, true, 2), (77, true, 10), (78, true, 10), (79, true, 20), (81, true, 10), (83, true, 10), (85, true, 20), (86, true, 10), (89, true, 20), (92, true, 20), (93, true, 1), (94, true, 4), (97, true, 110), (98, true, 10), (99, true, 110), (101, true, 10), (102, true, 10), (103, true, 110), (104, true, 20), (105, false, 100), (106, true, 220), (109, true, 10), (110, true, 345), (111, false, 11), (114, true, 10), (115, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse254_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf509 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse254)
    (cert := [(0, true, 90), (1, true, 6), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 12), (9, true, 6), (11, true, 6), (13, true, 2), (15, true, 2), (17, true, 6), (18, true, 6), (19, true, 6), (21, true, 2), (22, true, 2), (24, true, 2), (27, true, 2), (28, true, 8), (29, true, 6), (31, true, 102), (32, true, 90), (33, true, 12), (34, true, 12), (36, true, 12), (37, true, 2), (38, true, 6), (40, true, 12), (41, true, 102), (42, true, 15), (43, true, 6), (44, true, 3), (45, true, 12), (46, true, 2), (48, true, 10), (49, true, 12), (50, true, 2), (52, true, 2), (54, true, 2), (55, true, 14), (58, true, 6), (59, true, 6), (61, true, 6), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 14), (67, true, 6), (68, true, 12), (69, true, 2), (70, true, 6), (71, true, 12), (74, true, 9), (75, true, 9), (77, true, 2), (78, true, 2), (79, true, 14), (80, true, 2), (82, true, 2), (84, true, 14), (87, true, 2), (88, true, 14), (90, true, 8), (91, true, 6), (95, true, 2), (96, true, 4), (97, true, 96), (98, true, 12), (99, true, 102), (100, true, 6), (101, true, 12), (102, true, 12), (103, true, 102), (104, true, 24), (105, false, 90), (109, true, 12), (110, true, 129), (111, false, 9), (114, true, 12), (115, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse254_subset r hr


end ProofLab.Erdos1011N41
