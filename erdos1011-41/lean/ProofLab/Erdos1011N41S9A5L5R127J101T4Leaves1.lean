import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse1)
    (cert := [(0, true, 4), (2, true, 18), (3, true, 14), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (11, true, 18), (13, true, 14), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 14), (19, true, 4), (20, true, 10), (22, true, 44), (23, true, 14), (24, true, 18), (25, true, 18), (26, true, 226), (28, true, 4), (30, true, 4), (31, true, 4), (32, true, 14), (34, true, 26), (35, true, 14), (37, true, 14), (41, true, 2), (42, true, 12), (43, true, 32), (45, true, 4), (47, true, 18), (48, true, 14), (51, true, 22), (55, true, 8), (56, true, 8), (57, true, 14), (60, true, 2), (61, true, 6), (62, true, 14), (66, true, 14), (67, true, 32), (70, true, 14), (71, true, 8), (73, true, 6), (74, true, 32), (77, true, 14), (79, true, 32), (82, true, 18), (83, true, 14), (84, true, 4), (85, true, 5), (86, true, 18), (87, true, 18), (88, true, 18), (89, true, 18), (90, true, 18), (91, false, 14), (92, false, 14), (93, false, 32), (96, false, 26), (98, false, 226), (99, true, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse1)
    (cert := [(1, true, 160), (2, true, 160), (4, true, 50), (5, true, 110), (9, true, 160), (10, true, 160), (11, true, 160), (12, true, 30), (13, true, 110), (14, true, 80), (15, true, 80), (16, true, 80), (18, true, 110), (20, true, 50), (21, true, 60), (27, true, 160), (28, true, 80), (29, true, 1700), (30, true, 80), (31, true, 80), (33, true, 110), (36, true, 110), (38, true, 100), (39, true, 10), (40, true, 110), (44, true, 300), (45, true, 114), (46, true, 114), (47, true, 42), (49, true, 110), (50, true, 114), (51, true, 114), (52, true, 42), (53, true, 34), (54, true, 194), (56, true, 80), (57, true, 80), (58, true, 110), (59, true, 160), (63, true, 50), (64, true, 60), (65, true, 110), (68, true, 300), (69, true, 110), (72, true, 110), (75, true, 300), (76, true, 110), (78, true, 50), (80, true, 100), (81, true, 150), (82, true, 300), (84, true, 80), (85, true, 15), (87, true, 160), (88, true, 160), (89, true, 160), (90, true, 50), (91, false, 110), (92, false, 110), (93, false, 300), (98, true, 160), (99, false, 1700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
