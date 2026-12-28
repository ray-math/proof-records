import ProofLab.Erdos1011N41S8L5R127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (19, true, 1), (22, true, 18), (25, true, 2), (27, true, 6), (29, true, 2), (31, true, 6), (54, true, 2), (56, true, 2), (58, true, 2), (61, true, 2), (63, true, 1), (64, true, 1), (65, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 3), (72, true, 2), (76, false, 1), (77, false, 22)])
    (bcert := [(102, false, 2), (108, false, 2), (110, false, 2), (116, false, 2), (118, false, 2), (236, false, 2), (244, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse0)
    (cert := [(0, true, 24), (2, true, 24), (5, true, 14), (6, true, 6), (7, true, 10), (8, true, 4), (11, true, 4), (12, true, 10), (13, true, 4), (14, true, 4), (15, true, 112), (16, true, 14), (17, true, 14), (18, true, 4), (20, true, 14), (21, true, 50), (23, true, 24), (24, true, 4), (25, true, 14), (26, true, 4), (27, true, 4), (28, true, 10), (29, true, 14), (30, true, 14), (32, true, 10), (33, true, 130), (34, true, 4), (35, true, 18), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 4), (43, true, 18), (44, true, 4), (45, true, 4), (46, true, 2), (47, true, 2), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 14), (52, true, 18), (53, true, 32), (55, true, 4), (56, true, 2), (57, true, 16), (59, true, 4), (60, true, 14), (62, true, 14), (64, true, 28), (66, true, 7), (67, true, 28), (68, true, 14), (69, true, 24), (70, true, 24), (71, true, 28), (72, true, 10), (73, true, 10), (74, true, 4), (75, true, 4), (77, true, 10), (78, false, 50), (79, false, 130), (80, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
