import ProofLab.Erdos1011N41S9A5L5R127J101T5Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t5_sparse2)
    (cert := [(0, true, 170), (1, true, 170), (2, true, 170), (4, true, 170), (7, true, 170), (8, true, 170), (9, true, 170), (11, true, 10), (12, true, 85), (13, true, 85), (14, true, 85), (15, true, 10), (16, true, 10), (21, true, 170), (22, true, 170), (23, true, 85), (24, true, 85), (25, true, 85), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 170), (33, true, 102), (34, true, 102), (35, true, 51), (36, true, 10), (37, true, 85), (38, true, 85), (39, true, 85), (40, true, 170), (43, true, 102), (44, true, 102), (45, true, 51), (46, true, 17), (47, true, 187), (49, true, 10), (50, true, 10), (51, true, 140), (52, true, 40), (54, true, 10), (55, true, 10), (56, true, 130), (58, true, 50), (59, true, 10), (61, true, 150), (62, true, 30), (63, true, 50), (64, true, 130), (65, true, 10), (66, true, 75), (69, true, 170), (70, true, 160), (71, true, 170), (73, false, 10), (74, false, 10), (75, false, 180), (77, true, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t5_sparse2)
    (cert := [(2, true, 5), (3, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (9, true, 5), (10, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (17, true, 5), (18, true, 4), (19, true, 5), (20, true, 5), (23, true, 1), (24, true, 1), (25, true, 1), (31, true, 5), (32, true, 1), (33, true, 3), (34, true, 4), (38, true, 3), (39, true, 4), (41, true, 1), (42, true, 1), (43, true, 4), (44, true, 2), (45, true, 1), (48, true, 2), (51, true, 1), (53, true, 5), (57, true, 4), (58, true, 2), (60, true, 5), (62, true, 1), (63, true, 3), (64, true, 3), (66, true, 1), (67, true, 2), (68, true, 5), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 5), (75, false, 6), (76, true, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
