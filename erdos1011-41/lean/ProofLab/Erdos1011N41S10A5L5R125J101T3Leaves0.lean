import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 4), (10, true, 4), (11, true, 12), (12, true, 12), (13, true, 4), (14, true, 4), (15, true, 6), (19, true, 6), (20, true, 4), (23, true, 4), (24, true, 12), (25, true, 12), (27, true, 4), (28, true, 8), (29, true, 8), (30, true, 12), (31, true, 4), (32, true, 12), (33, true, 4), (34, true, 172), (35, true, 100), (39, true, 16), (40, true, 8), (42, true, 2), (44, true, 2), (45, true, 8), (47, true, 16), (48, true, 16), (50, true, 16), (52, true, 16), (54, true, 16), (55, true, 10), (57, true, 10), (59, true, 16), (60, true, 16), (62, true, 16), (64, true, 16), (65, true, 16), (66, true, 16), (68, true, 10), (69, true, 10), (70, true, 2), (72, true, 2), (73, true, 12), (74, true, 10), (76, true, 2), (77, true, 12), (78, true, 12), (80, true, 16), (84, true, 16), (85, true, 16), (86, true, 12), (87, true, 4), (88, true, 8), (90, true, 8), (91, true, 16), (93, true, 16), (95, true, 5), (98, true, 3), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 12), (103, true, 12), (113, false, 172), (114, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (5, true, 12), (6, true, 80), (7, true, 4), (8, true, 12), (9, true, 1), (11, true, 2), (13, true, 3), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 1), (24, true, 2), (25, true, 1), (26, true, 2), (28, true, 3), (30, true, 3), (32, true, 3), (34, true, 38), (36, true, 156), (37, true, 76), (38, true, 76), (39, true, 3), (41, true, 4), (43, true, 12), (46, true, 16), (47, true, 3), (48, true, 3), (49, true, 3), (51, true, 1), (53, true, 2), (54, true, 3), (56, true, 16), (58, true, 16), (59, true, 3), (60, true, 3), (61, true, 3), (63, true, 3), (65, true, 3), (66, true, 3), (67, true, 12), (68, true, 4), (71, true, 28), (73, true, 4), (75, true, 16), (77, true, 32), (79, true, 3), (81, true, 1), (82, true, 1), (83, true, 1), (85, true, 3), (86, true, 1), (87, true, 2), (88, true, 1), (89, true, 2), (91, true, 3), (92, true, 2), (94, true, 1), (96, true, 3), (97, true, 5), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, false, 76), (105, false, 76), (113, false, 38), (114, true, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
