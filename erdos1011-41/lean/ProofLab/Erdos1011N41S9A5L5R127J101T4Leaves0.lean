import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 6), (7, true, 4), (8, true, 4), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 64), (18, true, 2), (19, true, 90), (21, true, 2), (22, true, 2), (24, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (30, true, 18), (31, true, 6), (32, true, 6), (34, true, 8), (35, true, 6), (36, true, 6), (38, true, 4), (39, true, 8), (40, true, 2), (41, true, 2), (42, true, 8), (43, true, 4), (44, true, 8), (46, true, 8), (49, true, 18), (50, true, 8), (52, true, 8), (55, true, 18), (56, true, 4), (58, true, 4), (59, true, 18), (60, true, 18), (63, true, 2), (64, true, 3), (66, true, 4), (68, true, 4), (69, false, 8), (70, false, 8), (71, false, 18), (76, false, 64), (78, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse0)
    (cert := [(0, true, 160), (1, true, 160), (2, true, 160), (3, true, 160), (4, true, 160), (5, true, 160), (6, true, 30), (7, true, 110), (9, true, 80), (10, true, 80), (11, true, 80), (12, true, 110), (15, true, 50), (16, true, 60), (17, true, 1700), (18, true, 80), (20, true, 160), (21, true, 80), (22, true, 80), (23, true, 110), (25, true, 110), (27, true, 110), (29, true, 110), (30, true, 300), (31, true, 114), (32, true, 114), (33, true, 42), (34, true, 110), (35, true, 114), (36, true, 114), (37, true, 42), (38, true, 34), (39, true, 194), (40, true, 80), (41, true, 80), (42, true, 110), (43, true, 160), (44, true, 110), (45, true, 90), (47, true, 20), (48, true, 300), (50, true, 110), (51, true, 70), (53, true, 40), (54, true, 300), (57, true, 100), (58, true, 10), (59, true, 300), (61, true, 140), (62, true, 160), (63, true, 80), (64, true, 15), (65, true, 50), (66, true, 160), (67, true, 160), (68, true, 160), (69, false, 110), (70, false, 110), (71, false, 300), (76, false, 1700), (78, true, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
