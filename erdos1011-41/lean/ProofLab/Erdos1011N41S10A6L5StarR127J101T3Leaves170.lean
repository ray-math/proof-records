import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse170

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf340 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse170)
    (cert := [(0, true, 496), (2, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 234), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (14, true, 14), (15, true, 2), (16, true, 12), (17, true, 26), (19, true, 26), (20, true, 26), (21, true, 26), (22, true, 26), (23, true, 26), (24, true, 14), (26, true, 14), (28, true, 14), (29, true, 14), (30, true, 26), (31, true, 10), (32, true, 10), (33, true, 20), (34, true, 496), (36, true, 470), (37, true, 208), (38, true, 208), (39, true, 14), (42, true, 52), (43, true, 52), (44, true, 52), (45, true, 182), (46, true, 14), (51, true, 14), (52, true, 14), (54, true, 14), (55, true, 66), (57, true, 26), (58, true, 26), (60, true, 52), (62, true, 52), (63, true, 26), (64, true, 1094), (65, true, 26), (66, true, 14), (67, true, 14), (68, true, 14), (69, true, 14), (71, true, 66), (73, true, 104), (74, true, 14), (75, true, 104), (78, true, 52), (79, true, 104), (80, true, 26), (81, true, 26), (82, true, 14), (84, true, 14), (86, true, 66), (88, true, 14), (89, true, 2), (91, true, 12), (92, true, 66), (93, true, 14), (94, true, 66), (96, true, 66), (97, true, 7), (98, true, 19), (99, true, 470), (100, true, 26), (101, true, 496), (103, true, 26), (104, true, 26), (105, true, 496), (106, false, 208), (107, false, 182), (108, false, 470), (109, false, 208), (112, true, 1146)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse170_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf341 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse170)
    (cert := [(0, true, 110), (1, true, 8), (2, true, 8), (3, true, 8), (7, true, 8), (8, true, 36), (9, true, 8), (10, true, 2), (11, true, 8), (13, true, 10), (15, true, 8), (16, true, 2), (18, true, 2), (19, true, 8), (20, true, 2), (21, true, 8), (22, true, 8), (23, true, 2), (24, true, 10), (25, true, 8), (27, true, 2), (28, true, 10), (29, true, 10), (33, true, 20), (34, true, 110), (35, true, 366), (36, true, 102), (37, true, 28), (38, true, 28), (39, true, 10), (40, true, 8), (41, true, 2), (43, true, 10), (44, true, 10), (45, true, 200), (47, true, 10), (48, true, 8), (49, true, 8), (50, true, 190), (51, true, 10), (53, true, 10), (54, true, 10), (56, true, 20), (58, true, 6), (59, true, 4), (60, true, 10), (61, true, 6), (62, true, 4), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 2), (70, true, 8), (71, true, 20), (72, true, 6), (73, true, 14), (74, true, 10), (75, true, 16), (76, true, 4), (77, true, 6), (78, true, 4), (79, true, 20), (80, true, 8), (81, true, 2), (83, true, 10), (85, true, 10), (87, true, 20), (88, true, 10), (89, true, 6), (90, true, 4), (92, true, 20), (93, true, 10), (95, true, 20), (96, true, 20), (97, true, 5), (99, true, 102), (101, true, 110), (102, true, 8), (103, true, 8), (104, true, 8), (105, true, 476), (106, false, 28), (107, false, 200), (108, false, 102), (109, false, 28), (111, true, 206)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse170_subset r hr


end ProofLab.Erdos1011N41
