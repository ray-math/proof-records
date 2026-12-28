import ProofLab.Erdos1011N41S9A5L5R127J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t5_sparse0)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 80), (14, true, 8), (15, true, 8), (17, true, 8), (33, true, 352), (35, true, 8), (36, true, 8), (38, true, 8), (52, true, 96), (60, true, 52), (61, true, 52), (63, true, 14), (64, true, 59), (65, true, 59), (68, true, 37), (69, true, 53), (71, true, 15), (72, true, 15), (73, true, 74), (74, true, 7), (75, true, 23), (78, true, 96), (86, true, 96), (92, true, 16), (93, true, 80), (97, true, 16), (98, true, 16), (99, true, 16), (100, true, 16), (101, true, 16), (102, true, 16), (104, true, 8), (105, true, 40), (106, true, 16), (107, true, 16), (110, true, 16), (115, false, 96), (119, false, 352)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t5_sparse0)
    (cert := [(0, true, 1860), (1, true, 595), (5, true, 465), (6, true, 775), (7, true, 2300), (8, true, 1835), (9, true, 1525), (10, true, 920), (11, true, 155), (12, true, 155), (13, true, 155), (14, true, 1610), (15, true, 1610), (16, true, 155), (17, true, 1610), (18, true, 155), (19, true, 155), (20, true, 155), (21, true, 155), (22, true, 155), (23, true, 155), (24, true, 155), (25, true, 155), (26, true, 155), (27, true, 50), (28, true, 105), (29, true, 155), (30, true, 155), (31, true, 155), (32, true, 155), (34, true, 2300), (35, true, 1610), (36, true, 1610), (37, true, 155), (38, true, 1610), (39, true, 3140), (40, true, 155), (41, true, 155), (42, true, 155), (43, true, 155), (44, true, 155), (45, true, 155), (46, true, 155), (47, true, 155), (48, true, 155), (49, true, 155), (50, true, 130), (51, true, 25), (53, true, 460), (54, true, 460), (55, true, 2300), (56, true, 155), (57, true, 155), (58, true, 155), (59, true, 155), (60, true, 339), (61, true, 4244), (62, true, 247), (64, true, 1104), (65, true, 1104), (66, true, 2622), (67, true, 155), (68, true, 414), (69, true, 2869), (70, true, 765), (71, true, 845), (72, true, 3985), (75, true, 3220), (76, true, 155), (77, true, 1380), (79, true, 1840), (80, true, 155), (81, true, 155), (82, true, 155), (83, true, 155), (84, true, 155), (85, true, 920), (87, true, 2300), (88, true, 155), (89, true, 155), (90, true, 155), (91, true, 155), (94, true, 920), (95, true, 2300), (96, true, 155), (99, true, 2300), (100, true, 920), (103, true, 155), (104, true, 1610), (106, true, 2455), (107, true, 2455), (108, true, 2455), (109, true, 2455), (110, true, 2455), (111, true, 2300), (112, true, 155), (115, false, 3220), (116, false, 155), (119, true, 2300), (120, false, 3140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
