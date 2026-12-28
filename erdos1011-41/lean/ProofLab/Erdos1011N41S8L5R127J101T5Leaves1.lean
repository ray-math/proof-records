import ProofLab.Erdos1011N41S8L5R127J101T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse1)
    (cert := [(0, true, 34), (1, true, 6), (2, true, 28), (3, true, 14), (7, true, 6), (9, true, 6), (10, true, 34), (11, true, 8), (13, true, 28), (14, true, 22), (15, true, 6), (16, true, 182), (18, true, 28), (19, true, 28), (20, true, 6), (21, true, 34), (22, true, 34), (24, true, 6), (25, true, 42), (26, true, 6), (27, true, 6), (28, true, 6), (30, true, 4), (31, true, 2), (32, true, 6), (33, true, 42), (34, true, 6), (35, true, 6), (36, true, 6), (38, true, 6), (40, true, 42), (41, true, 6), (43, true, 28), (44, true, 14), (45, true, 84), (48, true, 6), (50, true, 22), (51, true, 10), (52, true, 16), (53, true, 2), (54, true, 4), (57, true, 6), (59, true, 28), (60, true, 14), (62, true, 21), (63, true, 34), (64, true, 34), (66, true, 34), (67, true, 26), (68, true, 28), (69, true, 6), (71, false, 42), (72, true, 50), (73, false, 182)])
    (bcert := [(230, false, 14), (236, false, 14), (238, false, 8), (244, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse1)
    (cert := [(0, true, 36), (2, true, 37), (3, true, 18), (4, true, 37), (5, true, 108), (6, true, 1), (8, true, 1), (12, true, 1), (13, true, 37), (14, true, 37), (17, true, 37), (18, true, 108), (19, true, 36), (22, true, 108), (23, true, 72), (24, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (31, true, 1), (32, true, 1), (34, true, 1), (35, true, 1), (37, true, 1), (39, true, 1), (42, true, 1), (46, true, 18), (47, true, 36), (49, true, 1), (50, true, 34), (52, true, 21), (54, true, 12), (55, true, 32), (56, true, 11), (57, true, 34), (58, true, 21), (59, true, 18), (60, true, 36), (61, true, 27), (63, true, 36), (64, true, 36), (65, true, 37), (66, true, 37), (67, true, 37), (68, true, 36), (70, true, 1), (71, false, 235), (72, true, 74), (73, true, 37)])
    (bcert := [(102, false, 54), (108, false, 54), (110, false, 71), (116, false, 54), (236, false, 72), (238, false, 162)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
