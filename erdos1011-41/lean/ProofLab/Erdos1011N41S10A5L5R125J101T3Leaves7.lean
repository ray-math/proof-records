import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse7)
    (cert := [(0, true, 20), (1, true, 20), (7, true, 20), (8, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 5), (15, true, 10), (16, true, 15), (17, true, 16), (20, true, 4), (21, true, 8), (22, true, 4), (23, true, 10), (24, true, 5), (27, true, 15), (29, true, 10), (31, true, 5), (32, true, 15), (33, true, 15), (35, true, 170), (38, true, 20), (39, true, 20), (41, true, 15), (42, true, 16), (43, true, 4), (44, true, 12), (46, true, 15), (48, true, 15), (49, true, 15), (52, true, 5), (53, true, 10), (54, true, 15), (56, true, 16), (57, true, 16), (59, true, 15), (61, true, 15), (62, true, 15), (63, true, 5), (65, true, 5), (66, true, 5), (67, true, 15), (71, true, 15), (72, true, 16), (74, true, 12), (75, true, 20), (76, true, 4), (80, true, 16), (81, true, 4), (82, true, 4), (85, true, 20), (86, true, 4), (87, true, 4), (88, true, 5), (90, true, 5), (91, true, 5), (93, true, 15), (94, true, 15), (96, true, 5), (97, true, 10), (98, true, 15), (100, true, 15), (103, true, 15), (104, true, 3), (105, true, 5), (108, true, 2), (110, true, 20), (111, true, 20), (112, true, 20), (113, true, 20), (114, true, 20), (115, true, 20), (117, true, 40), (118, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse7)
    (cert := [(0, true, 510), (2, true, 80), (3, true, 80), (4, true, 80), (5, true, 80), (6, true, 80), (8, true, 80), (9, true, 80), (10, true, 80), (12, true, 80), (13, true, 80), (15, true, 35), (16, true, 35), (18, true, 32), (19, true, 32), (25, true, 5), (26, true, 30), (28, true, 35), (30, true, 35), (32, true, 35), (34, true, 35), (36, true, 510), (37, true, 430), (38, true, 80), (39, true, 80), (40, true, 35), (42, true, 32), (44, true, 32), (45, true, 35), (47, true, 35), (50, true, 35), (51, true, 15), (52, true, 20), (55, true, 35), (56, true, 32), (57, true, 32), (58, true, 35), (60, true, 35), (62, true, 35), (64, true, 35), (68, true, 15), (69, true, 20), (70, true, 35), (73, true, 32), (77, true, 48), (78, true, 48), (79, true, 16), (80, true, 32), (81, true, 16), (83, true, 48), (84, true, 48), (89, true, 35), (92, true, 30), (93, true, 5), (95, true, 35), (96, true, 35), (98, true, 25), (99, true, 10), (101, true, 35), (102, true, 25), (103, true, 10), (106, true, 5), (107, true, 22), (109, true, 13), (110, true, 80), (111, true, 80), (112, true, 80), (113, true, 80), (114, true, 80), (115, true, 80), (117, true, 160), (118, true, 510), (119, false, 430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
