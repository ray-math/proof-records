import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse6)
    (cert := [(0, true, 55), (1, true, 5), (2, true, 50), (3, true, 10), (4, true, 5), (5, true, 5), (6, true, 25), (7, true, 5), (8, true, 25), (9, true, 25), (10, true, 5), (11, true, 25), (12, true, 5), (13, true, 25), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 25), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 300), (25, true, 5), (26, true, 75), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 50), (34, true, 40), (35, true, 425), (36, true, 425), (37, true, 5), (38, true, 25), (39, true, 25), (40, true, 5), (41, true, 25), (42, true, 5), (43, true, 25), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 25), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 25), (55, true, 5), (56, true, 25), (57, true, 50), (58, true, 25), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 27), (64, true, 27), (65, true, 21), (66, true, 25), (67, true, 25), (68, true, 25), (69, true, 25), (70, true, 5), (71, true, 50), (72, true, 32), (73, true, 32), (74, true, 11), (75, true, 2), (76, true, 52), (77, true, 25), (78, true, 5), (79, true, 25), (80, true, 75), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 25), (86, true, 5), (87, true, 25), (88, true, 75), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 5), (93, true, 25), (94, true, 75), (95, true, 5), (96, true, 75), (97, true, 5), (98, true, 25), (99, true, 355), (100, true, 330), (101, true, 130), (102, true, 130), (103, true, 430), (104, true, 50), (105, true, 5), (106, false, 325), (107, false, 100), (108, false, 75), (109, true, 940)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse6)
    (cert := [(24, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (99, true, 1), (100, true, 1), (103, true, 1), (106, false, 1), (108, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
