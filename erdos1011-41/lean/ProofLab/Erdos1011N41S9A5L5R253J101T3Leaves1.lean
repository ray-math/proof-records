import ProofLab.Erdos1011N41S9A5L5R253J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse1)
    (cert := [(0, true, 10), (2, true, 2), (3, true, 8), (4, true, 5), (5, true, 5), (6, true, 4), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 54), (14, true, 10), (16, true, 5), (17, true, 2), (18, true, 6), (19, true, 6), (22, true, 6), (24, true, 6), (26, true, 18), (27, true, 6), (28, true, 2), (29, true, 48), (30, true, 98), (32, true, 44), (33, true, 44), (41, true, 2), (42, true, 10), (43, true, 6), (44, true, 4), (45, true, 10), (46, true, 4), (47, true, 12), (48, true, 2), (49, true, 10), (50, true, 6), (52, true, 5), (53, true, 5), (55, true, 5), (56, true, 8), (57, true, 32), (58, false, 44), (59, false, 44), (60, true, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse1)
    (cert := [(1, true, 1), (4, true, 1), (9, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 1), (20, true, 1), (21, true, 1), (23, true, 9), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (31, true, 2), (34, true, 1), (35, true, 2), (36, true, 2), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 4), (44, true, 1), (46, true, 1), (51, true, 1), (53, true, 1), (54, true, 1), (56, true, 1), (59, true, 1), (61, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
