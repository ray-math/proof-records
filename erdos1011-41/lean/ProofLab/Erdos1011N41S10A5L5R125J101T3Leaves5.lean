import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse5)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 40), (7, true, 40), (8, true, 10), (9, true, 50), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 50), (16, true, 10), (19, true, 10), (20, true, 26), (21, true, 2), (23, true, 24), (26, true, 10), (28, true, 10), (29, true, 10), (32, true, 10), (34, true, 10), (36, true, 50), (37, true, 50), (40, true, 50), (41, true, 50), (43, true, 10), (45, true, 26), (47, true, 6), (49, true, 20), (51, true, 10), (53, true, 10), (56, true, 10), (58, true, 10), (61, true, 10), (63, true, 24), (64, true, 2), (65, true, 22), (66, true, 4), (70, true, 10), (72, true, 10), (74, true, 10), (75, true, 10), (78, true, 10), (79, true, 10), (82, true, 24), (83, true, 2), (89, true, 28), (90, true, 48), (91, true, 26), (93, true, 26), (94, true, 50), (97, true, 10), (99, true, 10), (101, true, 10), (103, true, 10), (104, true, 10), (107, true, 10), (108, true, 10), (111, true, 11), (113, true, 4), (114, true, 10), (115, true, 50), (116, true, 50), (117, true, 50), (118, true, 50), (119, true, 50), (120, true, 50), (125, true, 100), (126, true, 50), (127, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse5)
    (cert := [(4, true, 20), (5, true, 20), (6, true, 20), (9, true, 20), (12, true, 20), (13, true, 20), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 10), (18, true, 5), (20, true, 18), (22, true, 4), (23, true, 14), (24, true, 5), (25, true, 10), (27, true, 15), (30, true, 10), (31, true, 5), (32, true, 15), (33, true, 15), (35, true, 150), (38, true, 20), (39, true, 20), (42, true, 15), (44, true, 18), (46, true, 2), (48, true, 16), (50, true, 15), (52, true, 15), (54, true, 5), (55, true, 10), (57, true, 5), (59, true, 10), (60, true, 15), (62, true, 18), (67, true, 6), (68, true, 12), (69, true, 15), (71, true, 15), (73, true, 15), (76, true, 15), (77, true, 15), (80, true, 15), (81, true, 18), (84, true, 20), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 8), (92, true, 18), (93, true, 18), (95, true, 20), (96, true, 5), (98, true, 10), (99, true, 15), (100, true, 15), (102, true, 5), (103, true, 10), (104, true, 5), (105, true, 10), (106, true, 15), (108, true, 15), (109, true, 3), (110, true, 5), (112, true, 2), (115, true, 20), (116, true, 20), (117, true, 20), (118, true, 20), (119, true, 20), (120, true, 20), (124, true, 40), (125, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
