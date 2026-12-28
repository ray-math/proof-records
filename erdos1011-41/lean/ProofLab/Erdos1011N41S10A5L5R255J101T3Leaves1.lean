import ProofLab.Erdos1011N41S10A5L5R255J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse1)
    (cert := [(0, true, 10), (1, true, 20), (2, true, 20), (3, true, 10), (5, true, 10), (7, true, 20), (8, true, 20), (10, true, 10), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (18, true, 30), (19, true, 10), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 180), (27, true, 50), (29, true, 24), (30, true, 24), (31, true, 2), (32, true, 20), (33, true, 20), (34, true, 10), (35, true, 24), (36, true, 24), (37, true, 2), (38, true, 4), (39, true, 4), (42, true, 50), (43, true, 10), (44, true, 20), (45, true, 20), (46, true, 50), (48, true, 50), (50, true, 20), (51, true, 20), (52, true, 10), (53, true, 25), (54, true, 20), (56, true, 20), (58, true, 20), (59, true, 20), (60, true, 20), (61, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse1)
    (cert := [(4, true, 1), (6, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (25, true, 1), (26, true, 8), (28, true, 2), (29, true, 1), (30, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (40, true, 1), (41, true, 1), (45, true, 2), (47, true, 2), (49, true, 2), (50, true, 1), (52, true, 1), (53, true, 1), (55, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
