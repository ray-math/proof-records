import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse8)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 8), (3, true, 10), (7, true, 10), (10, true, 10), (11, true, 2), (12, true, 10), (14, true, 10), (15, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (22, true, 10), (24, true, 10), (26, true, 8), (27, true, 10), (28, true, 10), (29, true, 72), (31, true, 10), (33, true, 10), (34, true, 2), (35, true, 6), (38, true, 42), (39, true, 72), (42, true, 20), (45, true, 20), (47, true, 20), (48, true, 8), (50, true, 4), (51, true, 4), (52, true, 8), (53, true, 2), (54, true, 6), (55, true, 3), (56, true, 2), (57, true, 10), (58, true, 2), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (64, true, 42), (65, false, 20), (66, true, 62), (67, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse8)
    (cert := [(0, true, 10), (4, true, 10), (5, true, 72), (6, true, 8), (8, true, 2), (9, true, 10), (12, true, 10), (13, true, 10), (14, true, 8), (16, true, 2), (17, true, 10), (18, true, 10), (19, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (25, true, 8), (27, true, 10), (28, true, 10), (29, true, 94), (30, true, 62), (31, true, 22), (32, true, 32), (34, true, 4), (36, true, 2), (37, true, 2), (38, true, 72), (40, true, 62), (41, true, 20), (43, true, 62), (44, true, 20), (46, true, 20), (48, true, 6), (49, true, 2), (50, true, 8), (52, true, 8), (54, true, 8), (55, true, 3), (56, true, 2), (57, true, 10), (58, true, 10), (59, true, 2), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 12), (64, true, 72), (65, false, 82), (66, true, 146), (67, true, 42), (68, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
