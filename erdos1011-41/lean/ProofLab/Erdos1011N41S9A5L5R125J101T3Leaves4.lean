import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse4)
    (cert := [(0, true, 200), (1, true, 200), (3, true, 200), (4, true, 200), (5, true, 200), (7, true, 8), (9, true, 175), (10, true, 175), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 144), (20, true, 64), (23, true, 175), (25, true, 175), (27, true, 8), (29, true, 200), (30, true, 200), (31, true, 8), (32, true, 8), (34, true, 8), (36, true, 8), (38, true, 192), (39, true, 16), (41, true, 8), (44, true, 175), (45, true, 25), (46, true, 100), (47, true, 25), (48, true, 200), (49, true, 25), (51, true, 175), (52, true, 25), (53, true, 100), (54, true, 25), (55, true, 200), (56, true, 25), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 40), (63, true, 168), (64, true, 8), (66, true, 8), (67, true, 8), (68, true, 184), (70, true, 24), (71, true, 8), (74, true, 168), (75, true, 40), (77, true, 176), (79, true, 32), (81, true, 200), (82, true, 8), (83, true, 4), (84, true, 71), (86, true, 25), (87, true, 200), (88, true, 200), (89, true, 192), (90, true, 200), (91, true, 200), (103, true, 400)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse4)
    (cert := [(0, true, 38), (2, true, 30), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 2), (8, true, 35), (11, true, 30), (12, true, 5), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 38), (21, true, 40), (22, true, 40), (23, true, 5), (24, true, 30), (26, true, 35), (28, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (39, true, 36), (40, true, 6), (42, true, 2), (43, true, 35), (46, true, 10), (47, true, 5), (48, true, 40), (49, true, 20), (50, true, 35), (52, true, 40), (54, true, 10), (56, true, 5), (57, true, 20), (58, true, 2), (60, true, 2), (61, true, 2), (62, true, 20), (63, true, 22), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 28), (69, true, 14), (72, true, 2), (73, true, 10), (76, true, 32), (77, true, 36), (78, true, 6), (80, true, 10), (82, true, 32), (84, true, 15), (85, true, 1), (86, true, 4), (87, true, 40), (88, true, 40), (89, true, 40), (90, true, 10), (91, true, 40), (92, true, 40), (102, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
