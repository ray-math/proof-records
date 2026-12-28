import ProofLab.Erdos1011N41S9A5L5R253J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse2)
    (cert := [(0, true, 1), (1, true, 1), (5, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (14, true, 1), (17, true, 1), (18, true, 1), (20, true, 9), (23, true, 1), (24, true, 1), (26, true, 1), (27, true, 1), (28, true, 2), (30, true, 1), (31, true, 1), (32, true, 2), (34, true, 2), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 4), (44, true, 1), (46, true, 1), (50, true, 1), (52, true, 1), (54, true, 1), (57, true, 1), (58, true, 2), (60, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse2)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 6), (3, true, 5), (4, true, 2), (5, true, 5), (6, true, 7), (7, true, 4), (8, true, 1), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 4), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (21, true, 10), (22, true, 2), (23, true, 4), (24, true, 8), (25, true, 2), (26, true, 4), (27, true, 8), (29, true, 2), (30, true, 10), (31, true, 10), (33, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (41, true, 6), (42, true, 6), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 8), (47, true, 4), (48, true, 4), (49, true, 2), (51, true, 3), (52, true, 4), (53, true, 5), (54, true, 10), (55, true, 3), (56, true, 4), (57, true, 10), (58, true, 20), (60, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
