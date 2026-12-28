import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse150

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf300 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse150)
    (cert := [(0, true, 16), (1, true, 16), (3, true, 16), (5, true, 16), (7, true, 16), (8, true, 16), (10, true, 160), (11, true, 16), (12, true, 16), (13, true, 16), (16, true, 30), (17, true, 16), (18, true, 14), (19, true, 16), (21, true, 16), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (27, true, 4), (28, true, 26), (29, true, 12), (30, true, 16), (31, true, 2), (32, true, 30), (33, true, 30), (35, true, 62), (37, true, 166), (38, true, 16), (39, true, 144), (40, true, 390), (41, true, 898), (42, true, 594), (43, true, 144), (44, true, 144), (46, true, 30), (48, true, 32), (49, true, 32), (50, true, 32), (52, true, 208), (53, true, 30), (54, true, 30), (55, true, 30), (56, true, 30), (57, true, 62), (59, true, 16), (60, true, 16), (62, true, 16), (63, true, 16), (65, true, 32), (67, true, 30), (68, true, 30), (69, true, 30), (70, true, 30), (72, true, 62), (74, true, 64), (75, true, 30), (76, true, 64), (77, true, 32), (78, true, 64), (80, true, 32), (82, true, 30), (83, true, 30), (84, true, 62), (86, true, 30), (87, true, 30), (88, true, 62), (90, true, 30), (91, true, 62), (93, true, 62), (96, true, 15), (97, true, 1), (98, true, 16), (99, true, 594), (100, true, 182), (101, true, 16), (102, true, 16), (104, false, 166), (106, true, 550), (107, false, 594), (108, true, 898), (109, false, 208), (112, false, 144), (114, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse150_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf301 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse150)
    (cert := [(2, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 10), (14, true, 12), (15, true, 12), (19, true, 12), (20, true, 2), (21, true, 8), (22, true, 12), (23, true, 10), (24, true, 12), (25, true, 6), (26, true, 4), (34, true, 2), (35, true, 8), (36, true, 12), (38, true, 12), (40, true, 12), (45, true, 12), (47, true, 384), (48, true, 22), (49, true, 22), (51, true, 22), (58, true, 22), (59, true, 10), (60, true, 12), (61, true, 2), (62, true, 12), (63, true, 8), (64, true, 6), (65, true, 12), (66, true, 4), (71, true, 12), (73, true, 10), (74, true, 44), (76, true, 44), (77, true, 22), (79, true, 44), (81, true, 22), (85, true, 22), (89, true, 22), (92, true, 22), (94, true, 4), (95, true, 18), (97, true, 11), (98, true, 12), (99, true, 12), (100, true, 12), (102, true, 12), (103, true, 12), (106, true, 24), (114, true, 12), (116, false, 384)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse150_subset r hr


end ProofLab.Erdos1011N41
