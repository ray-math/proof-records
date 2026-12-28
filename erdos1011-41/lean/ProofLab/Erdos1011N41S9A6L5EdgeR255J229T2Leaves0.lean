import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse0)
    (cert := [(4, true, 2), (5, true, 2), (6, true, 2), (11, true, 18), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 2), (23, true, 134), (24, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 22), (32, true, 22), (34, true, 22), (36, true, 22), (37, true, 4), (38, true, 2), (40, true, 2), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 4), (45, true, 44), (47, true, 4), (48, true, 6), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 2), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 11), (62, true, 4), (63, false, 134)])
    (bcert := [(358, false, 18), (364, false, 18), (366, false, 18), (372, false, 18), (374, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (22, true, 2), (24, true, 2), (25, true, 12), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (39, true, 2), (46, true, 4), (47, true, 2), (54, true, 2), (58, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
