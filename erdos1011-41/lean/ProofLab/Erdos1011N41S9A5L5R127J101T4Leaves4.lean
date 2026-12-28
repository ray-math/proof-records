import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse4)
    (cert := [(0, true, 30), (1, true, 70), (2, true, 70), (3, true, 42), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 40), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 40), (12, true, 30), (13, true, 10), (14, true, 70), (15, true, 14), (16, true, 652), (18, true, 14), (19, true, 14), (20, true, 40), (21, true, 70), (22, true, 56), (23, true, 70), (24, true, 40), (25, true, 40), (26, true, 40), (27, true, 110), (29, true, 28), (30, true, 14), (31, true, 42), (32, true, 40), (33, true, 56), (34, true, 28), (35, true, 28), (36, true, 28), (37, true, 56), (39, true, 28), (40, true, 40), (41, true, 40), (43, true, 110), (44, true, 40), (45, true, 40), (47, true, 110), (48, true, 30), (49, true, 10), (50, true, 30), (51, true, 50), (52, true, 30), (53, true, 110), (55, true, 14), (57, true, 5), (58, true, 16), (60, true, 70), (61, true, 70), (62, true, 70), (63, true, 70), (64, true, 70), (65, false, 40), (66, false, 40), (67, false, 110), (70, true, 196), (72, true, 70), (73, false, 652)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse4)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (8, true, 1), (9, true, 1), (10, true, 1), (14, true, 4), (15, true, 1), (17, true, 4), (18, true, 1), (19, true, 1), (21, true, 4), (22, true, 3), (23, true, 4), (28, true, 4), (30, true, 3), (31, true, 2), (33, true, 3), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 3), (38, true, 1), (39, true, 1), (42, true, 4), (46, true, 4), (51, true, 4), (54, true, 4), (56, true, 1), (59, true, 1), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (67, false, 4), (70, true, 11), (72, true, 4), (73, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
