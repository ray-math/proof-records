import ProofLab.Erdos1011N41S10A4L7R501J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse0)
    (cert := [(3, true, 6), (4, true, 22), (5, true, 6), (6, true, 6), (8, true, 6), (10, true, 8), (12, true, 6), (13, true, 6), (14, true, 3), (15, true, 5), (16, true, 3), (17, true, 3), (19, true, 14), (20, true, 2), (21, true, 6), (22, true, 12), (23, true, 8), (24, true, 4), (25, true, 6), (26, true, 6), (29, true, 12), (34, true, 36), (38, true, 12), (43, true, 12), (45, true, 12), (47, true, 8), (48, true, 8), (50, true, 8), (51, true, 12), (54, true, 4), (55, true, 8), (57, true, 2), (58, true, 22), (60, true, 12), (63, true, 6), (64, true, 6), (66, true, 6), (67, true, 6), (68, true, 12), (71, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (77, true, 12), (78, true, 2), (79, true, 10), (80, true, 16), (82, true, 8), (84, true, 6), (86, true, 6), (88, true, 6), (89, true, 6), (90, true, 6), (92, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse0)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 7), (4, true, 18), (6, true, 4), (7, true, 8), (8, true, 8), (10, true, 23), (12, true, 8), (13, true, 8), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (19, true, 15), (21, true, 4), (22, true, 12), (23, true, 8), (24, true, 4), (25, true, 8), (27, true, 4), (29, true, 12), (35, true, 8), (36, true, 28), (39, true, 12), (41, true, 1), (42, true, 11), (46, true, 12), (47, true, 9), (49, true, 4), (50, true, 11), (51, true, 12), (54, true, 4), (55, true, 8), (56, true, 5), (58, true, 19), (61, true, 12), (63, true, 8), (65, true, 4), (66, true, 8), (67, true, 4), (69, true, 4), (70, true, 8), (71, true, 8), (72, true, 4), (74, true, 12), (76, true, 1), (77, true, 11), (79, true, 12), (80, true, 21), (82, true, 3), (84, true, 6), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (92, true, 8), (102, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse0)
    (cert := [(0, true, 1), (3, true, 1), (4, true, 1), (6, true, 2), (8, true, 7), (9, true, 1), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (28, true, 1), (29, true, 1), (35, true, 2), (37, true, 15), (40, true, 1), (43, true, 2), (44, true, 6), (46, true, 2), (50, true, 4), (52, true, 2), (53, true, 7), (55, true, 2), (59, true, 4), (62, true, 1), (63, true, 1), (66, true, 1), (70, true, 1), (71, true, 1), (75, true, 1), (76, true, 2), (79, true, 2), (81, true, 2), (83, true, 2), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 1), (91, false, 6), (92, true, 2), (93, false, 7), (102, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse0)
    (cert := [(30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (100, false, 1), (101, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
