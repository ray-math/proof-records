import ProofLab.Erdos1011N41S8L5R255J229T1Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R255J229t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 229 1 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(150, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 229 1 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(150, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R255J229t1_sparse0)
    (cert := [(0, true, 8), (1, true, 12), (2, true, 4), (3, true, 6), (4, true, 2), (5, true, 12), (6, true, 8), (7, true, 2), (10, true, 38), (11, true, 2), (12, true, 6), (13, true, 2), (14, true, 6), (15, true, 2), (16, true, 6), (18, true, 2), (19, true, 6), (20, true, 2), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 8), (25, true, 12), (26, true, 2), (27, true, 4), (28, true, 3), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 2), (33, true, 8), (34, true, 8), (35, true, 14), (36, true, 14), (37, true, 14), (38, true, 6), (39, true, 2), (40, true, 6), (41, false, 38), (42, false, 6)])
    (bcert := [(102, false, 6), (108, false, 6), (116, false, 6), (118, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R255J229t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R255J229t1_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 229 1 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(150, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 229 1 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(150, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R255J229t1_sparse0)
    (cert := [(0, true, 4), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 4), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 10), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 2), (27, true, 2), (28, true, 1), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 2), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 2), (39, true, 2), (41, false, 10), (42, true, 4)])
    (bcert := [(102, false, 2), (108, false, 2), (110, false, 2), (116, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R255J229t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
