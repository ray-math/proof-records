import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse4)
    (cert := [(4, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 5), (15, true, 10), (17, true, 5), (18, true, 5), (20, true, 5), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 12), (28, true, 15), (29, true, 15), (32, true, 15), (33, true, 5), (34, true, 10), (35, true, 10), (37, true, 5), (39, true, 170), (42, true, 20), (43, true, 20), (45, true, 15), (46, true, 16), (48, true, 16), (50, true, 15), (52, true, 15), (53, true, 10), (54, true, 5), (57, true, 15), (58, true, 15), (60, true, 16), (62, true, 16), (65, true, 15), (67, true, 15), (68, true, 15), (70, true, 15), (71, true, 15), (75, true, 15), (76, true, 16), (77, true, 20), (78, true, 16), (82, true, 8), (83, true, 4), (84, true, 4), (87, true, 16), (88, true, 20), (89, true, 15), (91, true, 10), (92, true, 5), (93, true, 15), (95, true, 5), (97, true, 10), (98, true, 10), (99, true, 5), (101, true, 15), (103, true, 10), (105, true, 5), (106, true, 1), (107, true, 5), (109, true, 4), (112, true, 20), (113, true, 20), (114, true, 20), (115, true, 20), (116, true, 20), (117, true, 20), (122, true, 40), (123, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse4)
    (cert := [(0, true, 510), (1, true, 80), (2, true, 80), (3, true, 80), (5, true, 80), (6, true, 80), (8, true, 80), (9, true, 80), (10, true, 80), (12, true, 80), (13, true, 80), (16, true, 35), (19, true, 35), (24, true, 32), (27, true, 32), (28, true, 35), (30, true, 35), (31, true, 25), (32, true, 10), (34, true, 35), (36, true, 5), (38, true, 30), (40, true, 510), (41, true, 430), (42, true, 80), (43, true, 80), (44, true, 35), (46, true, 32), (47, true, 32), (49, true, 35), (51, true, 35), (54, true, 35), (55, true, 10), (56, true, 25), (59, true, 35), (61, true, 32), (62, true, 16), (63, true, 16), (64, true, 35), (66, true, 35), (69, true, 35), (70, true, 35), (72, true, 10), (73, true, 25), (74, true, 35), (76, true, 32), (79, true, 16), (80, true, 48), (81, true, 48), (83, true, 32), (85, true, 32), (86, true, 80), (89, true, 35), (90, true, 35), (94, true, 35), (96, true, 35), (98, true, 20), (100, true, 15), (102, true, 35), (103, true, 15), (104, true, 20), (108, true, 5), (110, true, 22), (111, true, 13), (112, true, 80), (113, true, 80), (114, true, 80), (115, true, 80), (116, true, 80), (117, true, 80), (122, true, 160), (123, true, 510), (124, false, 430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
