import ProofLab.Erdos1011N41S8L5R127J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse1)
    (cert := [(0, true, 34), (1, true, 42), (2, true, 30), (3, true, 20), (5, true, 2), (6, true, 2), (8, true, 22), (9, true, 10), (11, true, 2), (12, true, 74), (13, true, 12), (14, true, 10), (15, true, 22), (16, true, 10), (17, true, 10), (18, true, 8), (20, true, 4), (21, true, 44), (23, true, 22), (24, true, 112), (25, true, 42), (27, true, 10), (28, true, 22), (29, true, 2), (31, true, 2), (32, true, 20), (33, true, 22), (34, true, 22), (35, true, 12), (36, true, 312), (38, true, 10), (39, true, 32), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 22), (49, true, 22), (51, true, 22), (52, true, 10), (53, true, 32), (54, true, 2), (57, true, 12), (59, true, 2), (60, true, 12), (61, true, 8), (62, true, 4), (63, true, 8), (64, true, 4), (65, true, 10), (67, true, 32), (68, true, 10), (70, true, 32), (72, true, 54), (73, true, 12), (76, true, 34), (78, true, 12), (80, true, 22), (83, true, 22), (85, true, 44), (86, true, 11), (87, true, 44), (88, true, 12), (89, true, 34), (90, true, 44), (91, true, 78), (92, true, 20), (93, true, 12), (94, true, 2), (95, true, 10), (96, false, 44), (97, true, 20), (98, false, 112), (99, false, 312), (100, true, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse1)
    (cert := [(0, true, 44), (1, true, 6), (2, true, 32), (3, true, 26), (4, true, 32), (5, true, 6), (6, true, 6), (7, true, 6), (10, true, 6), (13, true, 6), (15, true, 38), (19, true, 6), (22, true, 6), (24, true, 188), (25, true, 38), (26, true, 68), (28, true, 38), (29, true, 6), (30, true, 32), (31, true, 6), (33, true, 38), (34, true, 38), (35, true, 6), (37, true, 32), (39, true, 38), (40, true, 6), (42, true, 6), (44, true, 6), (46, true, 6), (48, true, 6), (50, true, 6), (53, true, 38), (55, true, 6), (56, true, 6), (58, true, 6), (60, true, 6), (61, true, 2), (62, true, 4), (63, true, 6), (66, true, 38), (69, true, 38), (71, true, 76), (74, true, 6), (75, true, 20), (76, true, 24), (77, true, 2), (79, true, 4), (81, true, 6), (82, true, 6), (84, true, 44), (86, true, 19), (87, true, 44), (88, true, 6), (89, true, 44), (90, true, 44), (91, true, 44), (92, true, 32), (93, true, 6), (94, true, 6), (98, false, 188), (99, true, 32), (100, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
