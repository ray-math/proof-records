import ProofLab.Erdos1011N41S10A5L7R501J149T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse5)
    (cert := [(0, true, 9), (4, true, 9), (5, true, 9), (6, true, 3), (9, true, 9), (10, true, 9), (13, true, 9), (14, true, 9), (15, true, 9), (16, true, 9), (17, true, 5), (19, true, 5), (20, true, 9), (21, true, 9), (22, true, 1), (23, true, 4), (24, true, 90), (26, true, 18), (28, true, 5), (31, true, 5), (33, true, 9), (34, true, 4), (35, true, 1), (36, true, 9), (37, true, 3), (38, true, 2), (39, true, 9), (40, true, 5), (41, true, 1), (42, true, 4), (43, true, 18), (44, true, 18), (46, true, 9), (47, true, 9), (48, true, 9), (49, true, 9), (50, true, 18), (52, true, 9), (53, true, 9), (54, true, 18), (55, true, 36), (58, true, 9), (59, true, 3), (60, true, 2), (61, true, 5), (63, true, 6), (64, true, 8), (65, true, 9), (66, true, 5), (67, true, 4), (68, true, 9), (70, true, 9), (73, false, 9), (77, true, 9), (78, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse5)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 1), (3, true, 3), (5, true, 1), (6, true, 4), (7, true, 1), (8, true, 4), (9, true, 10), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 4), (18, true, 2), (19, true, 2), (21, true, 4), (23, true, 2), (25, true, 4), (27, true, 4), (29, true, 2), (30, true, 6), (32, true, 2), (36, true, 6), (38, true, 2), (39, true, 10), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (46, true, 4), (48, true, 2), (49, true, 2), (51, true, 4), (52, true, 4), (54, true, 4), (56, true, 8), (57, true, 12), (58, true, 4), (60, true, 2), (62, true, 2), (64, true, 4), (65, true, 2), (66, true, 2), (68, true, 4), (69, true, 2), (70, true, 4), (71, true, 4), (72, false, 6), (73, false, 10), (77, true, 16), (78, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
