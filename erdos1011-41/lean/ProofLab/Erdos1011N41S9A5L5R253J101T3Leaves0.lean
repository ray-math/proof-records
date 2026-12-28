import ProofLab.Erdos1011N41S9A5L5R253J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (12, true, 10), (13, true, 30), (14, true, 20), (15, true, 20), (20, true, 20), (21, true, 20), (22, true, 12), (23, true, 48), (25, true, 20), (26, true, 25), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 20), (46, true, 21), (47, true, 18), (48, true, 21), (49, true, 31), (50, true, 9), (51, true, 41), (52, true, 21), (53, true, 15), (54, true, 10), (55, true, 15), (56, true, 20), (58, true, 10), (59, true, 10), (60, false, 85)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (13, true, 6), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (22, true, 4), (24, true, 4), (27, true, 2), (28, true, 4), (29, true, 2), (30, true, 42), (31, true, 8), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 8), (37, true, 2), (38, true, 2), (39, true, 4), (40, true, 8), (43, true, 16), (46, true, 4), (48, true, 4), (49, true, 2), (51, true, 2), (57, true, 4), (63, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
