import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse16)
    (cert := [(25, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (104, true, 1), (108, false, 1), (112, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse16)
    (cert := [(0, true, 210), (1, true, 20), (2, true, 190), (3, true, 30), (4, true, 20), (5, true, 20), (6, true, 95), (7, true, 20), (8, true, 95), (9, true, 95), (10, true, 20), (11, true, 95), (12, true, 20), (13, true, 95), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 95), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 855), (26, true, 570), (27, true, 20), (28, true, 20), (29, true, 190), (30, true, 160), (31, true, 1615), (32, true, 1615), (33, true, 10), (34, true, 10), (38, true, 95), (39, true, 95), (40, true, 20), (41, true, 95), (42, true, 20), (43, true, 95), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 95), (50, true, 20), (51, true, 20), (52, true, 20), (53, true, 20), (54, true, 95), (55, true, 20), (56, true, 95), (57, true, 95), (58, true, 190), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 102), (64, true, 102), (65, true, 81), (66, true, 95), (67, true, 95), (68, true, 95), (69, true, 95), (70, true, 20), (71, true, 190), (72, true, 122), (73, true, 122), (74, true, 41), (75, true, 7), (76, true, 197), (77, true, 95), (78, true, 20), (79, true, 95), (80, true, 285), (81, true, 20), (82, true, 10), (83, true, 10), (84, true, 20), (85, true, 20), (86, true, 95), (87, true, 20), (88, true, 95), (89, true, 285), (90, true, 20), (91, true, 20), (92, true, 20), (93, true, 20), (94, true, 95), (95, true, 285), (96, true, 20), (97, true, 285), (98, true, 20), (99, true, 95), (100, true, 1065), (101, true, 1065), (102, true, 685), (103, true, 780), (104, true, 1635), (105, true, 190), (106, true, 20), (107, false, 950), (108, false, 20), (109, false, 285), (110, false, 20), (111, true, 3580), (112, false, 665)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
