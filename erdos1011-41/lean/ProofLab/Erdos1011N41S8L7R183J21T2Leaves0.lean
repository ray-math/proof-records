import ProofLab.Erdos1011N41S8L7R183J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R183J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 183 21 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 183 21 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R183J21t2_sparse0)
    (cert := [(2, true, 2), (3, true, 12), (4, true, 2), (5, true, 4), (7, true, 2), (10, true, 14), (11, true, 4), (12, true, 4), (13, true, 14), (15, true, 14), (16, true, 4), (20, true, 14), (21, true, 4), (22, true, 14), (23, true, 4), (24, true, 38), (27, true, 4), (28, true, 4), (29, true, 2), (32, true, 8), (33, true, 4), (34, true, 4), (35, true, 8), (38, true, 8), (41, true, 6), (42, true, 12), (48, true, 9), (49, true, 10), (50, true, 4), (51, true, 8), (52, true, 2), (56, true, 2), (58, true, 2), (59, false, 38)])
    (bcert := [(1188, false, 2), (1190, false, 2), (1192, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1316, false, 2), (1318, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R183J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R183J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 183 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 183 21 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R183J21t2_sparse0)
    (cert := [(0, true, 24), (1, true, 8), (2, true, 12), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 8), (9, true, 4), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 2), (14, true, 8), (17, true, 16), (18, true, 8), (19, true, 8), (20, true, 12), (21, true, 14), (23, true, 16), (25, true, 16), (26, true, 8), (27, true, 4), (29, true, 8), (30, true, 6), (31, true, 4), (33, true, 4), (36, true, 4), (37, true, 4), (39, true, 8), (40, true, 2), (41, true, 12), (42, true, 12), (43, true, 16), (44, true, 4), (45, true, 6), (46, true, 6), (47, true, 2), (48, true, 1), (49, true, 24), (50, true, 16), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 16)])
    (bcert := [(1188, false, 4), (1190, false, 4), (1192, false, 4), (1204, false, 4), (1208, false, 4), (1316, false, 4), (1318, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R183J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
