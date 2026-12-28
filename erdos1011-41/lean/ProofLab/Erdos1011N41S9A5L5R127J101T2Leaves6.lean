import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse6)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 8), (5, true, 10), (8, true, 2), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 6), (25, true, 2), (26, true, 10), (27, true, 52), (29, true, 10), (31, true, 10), (33, true, 10), (34, true, 8), (36, true, 20), (37, true, 10), (38, true, 10), (39, true, 10), (41, true, 20), (43, true, 20), (44, true, 6), (46, true, 2), (47, true, 4), (48, true, 4), (51, true, 8), (52, true, 8), (54, true, 3), (55, true, 2), (56, true, 10), (57, true, 10), (58, true, 2), (59, true, 10), (60, true, 10), (61, true, 10), (64, false, 30), (65, false, 10), (66, true, 10), (67, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse6)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 42), (4, true, 8), (6, true, 2), (7, true, 10), (10, true, 10), (11, true, 10), (12, true, 8), (14, true, 2), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (20, true, 10), (21, true, 10), (22, true, 2), (24, true, 6), (26, true, 10), (28, true, 64), (29, true, 10), (30, true, 42), (31, true, 22), (32, true, 32), (34, true, 8), (35, true, 10), (36, true, 20), (38, true, 20), (40, true, 20), (42, true, 20), (45, true, 8), (48, true, 2), (49, true, 6), (50, true, 8), (52, true, 4), (53, true, 4), (54, true, 3), (55, true, 2), (56, true, 10), (57, true, 10), (58, true, 2), (59, true, 10), (60, true, 10), (62, true, 12), (63, true, 10), (64, false, 20), (65, false, 52), (66, true, 10), (67, true, 54), (68, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
