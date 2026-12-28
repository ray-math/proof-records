import ProofLab.Erdos1011N41S8L5R127J101T4Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse11)
    (cert := [(0, true, 146), (1, true, 126), (2, true, 132), (5, true, 18), (6, true, 32), (7, true, 18), (8, true, 32), (9, true, 114), (11, true, 18), (12, true, 132), (13, true, 132), (14, true, 6), (15, true, 26), (16, true, 114), (17, true, 114), (18, true, 722), (20, true, 18), (21, true, 114), (22, true, 12), (23, true, 38), (24, true, 38), (25, true, 38), (26, true, 126), (27, true, 114), (28, true, 20), (30, true, 18), (31, true, 12), (32, true, 132), (34, true, 12), (36, true, 30), (38, true, 12), (39, true, 20), (40, true, 32), (41, true, 20), (42, true, 18), (43, true, 12), (44, true, 132), (46, true, 12), (47, true, 30), (49, true, 12), (50, true, 20), (51, true, 32), (52, true, 20), (53, true, 56), (54, true, 76), (55, true, 12), (56, true, 114), (58, true, 246), (60, true, 12), (61, true, 54), (62, true, 30), (63, true, 60), (65, true, 12), (66, true, 20), (67, true, 32), (69, true, 134), (71, true, 57), (72, true, 32), (73, true, 146), (74, true, 164), (75, true, 164), (76, true, 164), (77, true, 114), (78, true, 20), (79, true, 12), (80, true, 18), (81, true, 264), (82, true, 12), (83, true, 114), (84, false, 722)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse11)
    (cert := [(0, true, 7), (1, true, 1), (2, true, 6), (3, true, 4), (4, true, 1), (6, true, 1), (8, true, 1), (10, true, 6), (12, true, 2), (13, true, 5), (14, true, 1), (16, true, 6), (17, true, 6), (19, true, 6), (21, true, 6), (22, true, 1), (23, true, 6), (26, true, 7), (27, true, 6), (29, true, 30), (31, true, 1), (33, true, 6), (34, true, 1), (35, true, 1), (37, true, 1), (40, true, 1), (43, true, 1), (45, true, 6), (46, true, 1), (47, true, 1), (48, true, 1), (51, true, 1), (53, true, 6), (55, true, 1), (57, true, 6), (59, true, 12), (60, true, 1), (61, true, 3), (63, true, 4), (64, true, 1), (68, true, 1), (70, true, 6), (71, true, 3), (72, true, 7), (73, true, 1), (74, true, 7), (75, true, 7), (76, true, 7), (77, true, 6), (79, true, 1), (81, true, 7), (82, true, 1), (83, true, 6), (84, true, 6), (85, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
