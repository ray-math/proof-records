import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse298

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf596 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse298)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 6), (8, true, 6), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 20), (18, true, 100), (19, true, 104), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 6), (24, true, 86), (25, true, 7), (26, true, 14), (27, true, 90), (30, true, 7), (31, true, 7), (32, true, 14), (33, true, 190), (34, true, 6), (35, true, 14), (36, true, 8), (37, true, 6), (38, true, 6), (39, true, 6), (42, true, 20), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 8), (51, true, 8), (52, true, 4), (54, true, 7), (55, true, 14), (56, true, 6), (57, true, 7), (58, true, 14), (59, true, 14), (60, true, 7), (61, true, 6), (62, true, 6), (65, true, 20), (66, true, 6), (67, true, 6), (70, true, 20), (71, true, 4), (72, true, 2), (73, true, 20), (74, true, 20), (77, true, 6), (78, true, 1), (79, true, 14), (80, true, 14), (81, true, 14), (82, true, 14), (84, true, 28), (85, true, 218), (88, false, 86), (89, true, 204), (90, true, 22), (91, true, 14), (92, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse298_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf597 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse298)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 4), (8, true, 4), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 4), (13, true, 4), (14, true, 4), (16, true, 4), (17, true, 26), (18, true, 170), (19, true, 22), (20, true, 22), (21, true, 22), (22, true, 22), (23, true, 4), (24, true, 148), (25, true, 11), (26, true, 22), (28, true, 22), (29, true, 170), (30, true, 11), (31, true, 11), (32, true, 22), (34, true, 4), (35, true, 18), (36, true, 18), (37, true, 4), (38, true, 4), (40, true, 4), (41, true, 26), (43, true, 11), (44, true, 11), (45, true, 11), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 18), (52, true, 2), (53, true, 6), (54, true, 11), (55, true, 22), (56, true, 4), (57, true, 11), (58, true, 22), (59, true, 22), (60, true, 11), (61, true, 4), (63, true, 4), (64, true, 26), (66, true, 4), (68, true, 4), (69, true, 26), (72, true, 4), (73, true, 26), (75, true, 18), (76, true, 8), (77, true, 4), (78, true, 7), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (84, true, 44), (85, true, 214), (88, false, 148), (89, true, 22), (90, true, 36), (91, true, 22), (92, true, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse298_subset r hr


end ProofLab.Erdos1011N41
