import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse3)
    (cert := [(0, true, 160), (4, true, 170), (6, true, 170), (7, true, 170), (8, true, 170), (9, true, 10), (11, true, 85), (12, true, 85), (13, true, 85), (14, true, 10), (17, true, 10), (18, true, 170), (19, true, 170), (20, true, 170), (21, true, 170), (23, true, 85), (24, true, 85), (25, true, 85), (26, true, 10), (31, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (36, true, 170), (37, true, 102), (38, true, 102), (39, true, 51), (41, true, 10), (42, true, 102), (43, true, 102), (44, true, 51), (45, true, 17), (46, true, 187), (48, true, 85), (49, true, 85), (50, true, 85), (51, true, 170), (53, true, 10), (55, true, 10), (57, true, 30), (59, true, 150), (60, true, 10), (61, true, 10), (62, true, 120), (63, true, 60), (65, true, 10), (66, true, 130), (68, true, 50), (70, true, 150), (72, true, 30), (73, true, 10), (74, true, 75), (77, true, 170), (78, true, 170), (79, true, 170), (80, true, 170), (81, true, 170), (83, false, 10), (84, false, 10), (85, false, 180), (89, true, 680)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse3)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 42), (5, true, 70), (6, true, 70), (8, true, 70), (10, true, 50), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 20), (15, true, 30), (16, true, 50), (22, true, 752), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 50), (27, true, 70), (28, true, 56), (29, true, 70), (30, true, 50), (32, true, 50), (33, true, 50), (35, true, 120), (37, true, 28), (38, true, 14), (39, true, 42), (40, true, 50), (42, true, 56), (44, true, 28), (47, true, 28), (48, true, 56), (49, true, 28), (52, true, 28), (53, true, 50), (54, true, 10), (56, true, 40), (58, true, 120), (60, true, 50), (61, true, 50), (62, true, 120), (64, true, 50), (67, true, 120), (69, true, 10), (70, true, 20), (71, true, 20), (72, true, 70), (73, true, 14), (75, true, 15), (76, true, 6), (77, true, 70), (79, true, 70), (80, true, 70), (81, true, 20), (82, true, 70), (83, false, 50), (84, false, 50), (85, false, 120), (88, true, 196), (90, false, 752)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
