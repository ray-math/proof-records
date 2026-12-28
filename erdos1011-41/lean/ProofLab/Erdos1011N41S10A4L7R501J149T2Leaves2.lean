import ProofLab.Erdos1011N41S10A4L7R501J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse2)
    (cert := [(31, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (80, false, 1), (85, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse2)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 4), (6, true, 2), (8, true, 2), (9, true, 4), (11, true, 4), (13, true, 2), (14, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (34, true, 4), (37, true, 2), (38, true, 2), (42, true, 2), (46, true, 4), (50, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 4), (62, true, 2), (66, true, 2), (68, true, 2), (73, true, 4), (74, true, 1), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, false, 2), (81, true, 2), (82, false, 2), (84, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse2)
    (cert := [(38, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (82, false, 1), (83, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse2)
    (cert := [(0, true, 28), (1, true, 14), (2, true, 14), (4, true, 34), (5, true, 6), (7, true, 28), (8, true, 8), (9, true, 2), (10, true, 6), (11, true, 34), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (18, true, 14), (19, true, 20), (20, true, 14), (22, true, 14), (23, true, 14), (25, true, 14), (26, true, 28), (28, true, 14), (30, true, 14), (32, true, 14), (33, true, 22), (35, true, 6), (36, true, 14), (39, true, 12), (40, true, 28), (41, true, 14), (43, true, 14), (44, true, 12), (45, true, 16), (51, true, 14), (52, true, 14), (53, true, 14), (55, true, 14), (56, true, 14), (59, true, 14), (67, true, 14), (69, true, 4), (70, true, 10), (71, true, 6), (72, true, 12), (73, true, 10), (74, true, 7), (75, true, 28), (76, true, 14), (77, true, 28), (78, true, 28), (79, true, 14), (81, true, 28), (82, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
