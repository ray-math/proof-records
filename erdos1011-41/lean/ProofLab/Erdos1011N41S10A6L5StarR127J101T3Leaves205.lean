import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse205

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf410 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse205)
    (cert := [(0, true, 246), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (6, true, 26), (7, true, 26), (9, true, 130), (10, true, 26), (11, true, 20), (12, true, 6), (13, true, 6), (15, true, 6), (17, true, 26), (19, true, 26), (20, true, 26), (22, true, 6), (23, true, 2), (25, true, 4), (26, true, 6), (27, true, 6), (29, true, 12), (30, true, 20), (33, true, 246), (34, true, 220), (35, true, 104), (36, true, 104), (39, true, 6), (41, true, 26), (44, true, 26), (45, true, 26), (47, true, 52), (49, true, 26), (50, true, 454), (51, true, 6), (52, true, 6), (54, true, 6), (56, true, 6), (58, true, 32), (61, true, 26), (62, true, 26), (63, true, 26), (64, true, 6), (65, true, 6), (67, true, 6), (69, true, 6), (71, true, 32), (73, true, 26), (74, true, 26), (77, true, 6), (79, true, 52), (80, true, 26), (82, true, 52), (84, true, 26), (85, true, 6), (87, true, 6), (88, true, 32), (89, true, 6), (91, true, 4), (92, true, 2), (93, true, 32), (95, true, 6), (97, true, 32), (99, true, 14), (100, true, 18), (101, true, 3), (102, true, 10), (105, true, 220), (107, true, 246), (108, true, 26), (109, true, 26), (110, true, 26), (111, true, 246), (112, false, 104), (113, true, 480), (114, false, 220), (115, true, 78), (116, false, 26), (117, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse205_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf411 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse205)
    (cert := [(0, true, 116), (1, true, 28), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 16), (8, true, 28), (9, true, 28), (10, true, 28), (12, true, 28), (14, true, 12), (15, true, 12), (16, true, 14), (18, true, 14), (20, true, 14), (21, true, 12), (24, true, 12), (26, true, 12), (28, true, 12), (29, true, 4), (30, true, 16), (31, true, 16), (32, true, 4), (33, true, 116), (34, true, 88), (37, true, 116), (38, true, 320), (40, true, 12), (41, true, 14), (42, true, 29), (43, true, 14), (45, true, 28), (46, true, 28), (47, true, 28), (48, true, 57), (49, true, 28), (51, true, 12), (53, true, 12), (55, true, 12), (57, true, 12), (59, true, 40), (60, true, 14), (62, true, 14), (63, true, 14), (64, true, 12), (66, true, 12), (68, true, 12), (70, true, 12), (72, true, 40), (75, true, 14), (76, true, 28), (77, true, 12), (78, true, 27), (79, true, 15), (81, true, 14), (83, true, 28), (85, true, 12), (86, true, 12), (88, true, 40), (90, true, 12), (92, true, 12), (94, true, 40), (96, true, 12), (98, true, 40), (100, true, 40), (103, true, 6), (104, true, 8), (105, true, 88), (106, true, 28), (107, true, 116), (109, true, 28), (110, true, 28), (111, true, 116), (113, true, 28), (114, false, 88), (115, true, 141), (116, false, 43), (117, true, 116), (118, false, 320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse205_subset r hr


end ProofLab.Erdos1011N41
