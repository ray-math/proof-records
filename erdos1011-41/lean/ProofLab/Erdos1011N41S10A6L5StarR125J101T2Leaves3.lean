import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse3)
    (cert := [(2, true, 20), (3, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (9, true, 8), (10, true, 20), (11, true, 8), (12, true, 4), (14, true, 4), (15, true, 12), (18, true, 4), (19, true, 8), (20, true, 4), (22, true, 4), (25, true, 4), (27, true, 4), (28, true, 4), (29, true, 12), (31, true, 12), (32, true, 128), (35, true, 20), (36, true, 148), (38, true, 4), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 4), (44, true, 8), (46, true, 4), (47, true, 8), (48, true, 4), (50, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (56, true, 24), (58, true, 20), (59, true, 20), (60, true, 12), (62, true, 12), (63, true, 4), (64, true, 4), (67, true, 4), (68, true, 4), (70, true, 4), (72, true, 24), (74, true, 4), (76, true, 4), (77, true, 8), (83, true, 12), (84, true, 20), (85, true, 12), (86, true, 20), (90, true, 12), (94, true, 4), (96, true, 4), (97, true, 4), (98, true, 24), (101, true, 4), (103, true, 4), (104, true, 4), (105, true, 24), (107, true, 4), (109, true, 8), (110, true, 16), (112, true, 16), (114, true, 8), (115, true, 16), (116, true, 8), (118, true, 5), (119, true, 2), (120, true, 3), (121, true, 20), (122, true, 148), (123, true, 20), (124, true, 20), (125, true, 20), (126, true, 20), (128, false, 128), (129, true, 40), (131, true, 60), (132, true, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse3)
    (cert := [(0, true, 380), (1, true, 380), (4, true, 380), (5, true, 380), (6, true, 380), (7, true, 380), (8, true, 380), (9, true, 100), (10, true, 380), (11, true, 280), (13, true, 80), (14, true, 80), (16, true, 342), (17, true, 342), (21, true, 80), (23, true, 20), (24, true, 60), (25, true, 80), (26, true, 80), (28, true, 80), (30, true, 160), (31, true, 300), (33, true, 380), (34, true, 3780), (37, true, 3400), (39, true, 80), (45, true, 342), (47, true, 342), (49, true, 80), (50, true, 80), (51, true, 80), (53, true, 80), (55, true, 80), (57, true, 460), (61, true, 342), (62, true, 342), (65, true, 80), (66, true, 80), (68, true, 60), (69, true, 20), (71, true, 80), (73, true, 460), (75, true, 80), (76, true, 266), (78, true, 38), (79, true, 38), (80, true, 190), (81, true, 380), (82, true, 114), (83, true, 38), (85, true, 342), (86, true, 38), (87, true, 190), (88, true, 38), (89, true, 38), (90, true, 38), (91, true, 380), (92, true, 40), (93, true, 40), (95, true, 80), (97, true, 80), (99, true, 460), (100, true, 80), (102, true, 80), (104, true, 80), (106, true, 460), (108, true, 80), (109, true, 260), (111, true, 200), (112, true, 160), (113, true, 300), (116, true, 460), (117, true, 40), (118, true, 131), (120, true, 19), (121, true, 380), (122, true, 380), (123, true, 380), (124, true, 3780), (125, true, 380), (126, true, 380), (128, true, 4160), (129, false, 80), (130, false, 3400)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
