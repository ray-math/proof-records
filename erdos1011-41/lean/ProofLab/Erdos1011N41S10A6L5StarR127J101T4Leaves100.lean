import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse100

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf200 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse100)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 4), (17, true, 4), (18, true, 5), (20, true, 5), (21, true, 5), (23, true, 4), (24, true, 4), (25, true, 4), (27, true, 4), (28, true, 14), (29, true, 116), (30, true, 10), (31, true, 34), (33, true, 6), (34, true, 4), (35, true, 140), (36, true, 106), (38, true, 5), (40, true, 5), (41, true, 5), (42, true, 24), (44, true, 4), (45, true, 4), (46, true, 4), (48, true, 4), (49, true, 14), (50, true, 5), (53, true, 5), (54, true, 5), (56, true, 4), (58, true, 2), (59, true, 2), (60, true, 4), (61, true, 4), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 4), (68, true, 10), (69, true, 5), (73, true, 5), (74, true, 10), (76, true, 4), (77, true, 4), (79, true, 14), (80, true, 4), (81, true, 4), (83, true, 14), (84, true, 4), (86, true, 2), (87, true, 12), (91, true, 2), (92, true, 3), (94, true, 10), (95, true, 10), (97, true, 10), (99, false, 14), (101, true, 160), (102, true, 6), (103, false, 106), (104, false, 14), (105, true, 140), (106, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse100_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf201 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse100)
    (cert := [(0, true, 66), (1, true, 66), (3, true, 22), (4, true, 66), (5, true, 22), (9, true, 44), (10, true, 66), (11, true, 66), (12, true, 66), (14, true, 66), (15, true, 18), (16, true, 18), (18, true, 44), (19, true, 22), (20, true, 22), (22, true, 44), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (28, true, 84), (29, true, 538), (30, true, 66), (31, true, 110), (32, true, 44), (33, true, 48), (34, true, 18), (35, true, 538), (36, true, 472), (37, true, 22), (38, true, 22), (39, true, 44), (41, true, 44), (43, true, 66), (44, true, 18), (45, true, 18), (46, true, 18), (47, true, 18), (49, true, 84), (51, true, 44), (52, true, 44), (55, true, 44), (56, true, 12), (57, true, 6), (58, true, 18), (60, true, 18), (61, true, 6), (62, true, 12), (63, true, 22), (65, true, 22), (66, true, 66), (67, true, 18), (68, true, 66), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (74, true, 66), (75, true, 22), (76, true, 18), (78, true, 18), (79, true, 84), (80, true, 18), (82, true, 18), (83, true, 84), (85, true, 18), (86, true, 48), (88, true, 36), (89, true, 9), (90, true, 2), (92, true, 22), (93, true, 44), (95, true, 66), (96, true, 66), (97, true, 66), (98, true, 66), (99, false, 84), (101, true, 714), (102, true, 48), (103, false, 472), (104, false, 84), (105, true, 538), (106, true, 66), (107, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse100_subset r hr


end ProofLab.Erdos1011N41
