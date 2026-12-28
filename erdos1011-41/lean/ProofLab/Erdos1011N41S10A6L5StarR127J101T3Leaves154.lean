import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse154

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf308 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse154)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 10), (3, true, 14), (9, true, 14), (10, true, 4), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 14), (20, true, 12), (21, true, 10), (22, true, 2), (24, true, 12), (26, true, 14), (28, true, 14), (29, true, 14), (31, true, 14), (35, true, 28), (38, true, 280), (39, true, 14), (40, true, 14), (41, true, 364), (42, true, 10), (43, true, 14), (44, true, 84), (45, true, 70), (46, true, 14), (48, true, 12), (50, true, 12), (52, true, 12), (53, true, 70), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 14), (61, true, 28), (63, true, 12), (64, true, 12), (66, true, 12), (69, true, 14), (70, true, 14), (71, true, 14), (72, true, 14), (73, true, 28), (74, true, 2), (75, true, 14), (76, true, 10), (78, true, 14), (80, true, 24), (81, true, 2), (83, true, 4), (84, true, 6), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 20), (90, true, 10), (92, true, 14), (93, true, 14), (94, true, 28), (95, true, 14), (96, true, 14), (97, true, 28), (98, true, 14), (100, true, 28), (101, true, 28), (102, true, 5), (104, true, 2), (105, true, 4), (106, true, 70), (107, true, 294), (108, true, 14), (109, true, 14), (110, true, 14), (111, false, 280), (113, true, 392), (114, false, 70), (115, true, 84), (116, false, 70), (117, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse154_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf309 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse154)
    (cert := [(0, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 4), (9, true, 88), (10, true, 14), (11, true, 14), (12, true, 14), (14, true, 14), (16, true, 10), (18, true, 10), (19, true, 14), (23, true, 14), (24, true, 14), (25, true, 10), (27, true, 10), (30, true, 10), (32, true, 10), (33, true, 4), (34, true, 4), (36, true, 12), (37, true, 4), (38, true, 274), (39, true, 14), (40, true, 14), (44, true, 84), (45, true, 70), (46, true, 10), (47, true, 74), (49, true, 14), (51, true, 14), (54, true, 14), (55, true, 330), (56, true, 88), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 24), (62, true, 14), (65, true, 14), (66, true, 14), (67, true, 42), (68, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 24), (74, true, 28), (77, true, 10), (79, true, 14), (81, true, 14), (82, true, 14), (89, true, 28), (91, true, 14), (92, true, 10), (93, true, 10), (94, true, 24), (95, true, 10), (96, true, 10), (97, true, 24), (99, true, 10), (100, true, 24), (101, true, 24), (102, true, 5), (103, true, 2), (105, true, 14), (106, true, 84), (107, true, 288), (109, true, 14), (111, false, 274), (113, true, 28), (114, false, 70), (115, true, 84), (116, true, 432), (117, false, 42), (118, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse154_subset r hr


end ProofLab.Erdos1011N41
