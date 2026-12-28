import ProofLab.Erdos1011N41S10A4L7R247J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t3_sparse0)
    (cert := [(0, true, 42), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 42), (5, true, 70), (6, true, 70), (7, true, 257), (8, true, 28), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 28), (13, true, 70), (14, true, 70), (17, true, 34), (18, true, 28), (19, true, 70), (20, true, 34), (21, true, 14), (22, true, 14), (23, true, 34), (24, true, 70), (25, true, 70), (26, true, 2), (27, true, 32), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 28), (33, true, 28), (34, true, 104), (36, true, 28), (37, true, 327), (42, true, 104), (46, true, 187), (52, true, 104), (53, true, 28), (54, true, 28), (55, true, 28), (56, true, 14), (57, true, 14), (59, true, 104), (61, true, 28), (62, true, 28), (64, true, 208), (66, true, 28), (67, true, 28), (69, true, 85), (70, true, 19), (74, true, 208), (76, true, 38), (77, true, 66), (81, true, 70), (83, true, 87), (84, true, 51), (85, true, 28), (86, true, 28), (87, true, 28), (88, true, 28), (89, true, 28), (90, true, 24), (91, true, 70), (92, true, 70), (93, true, 28), (94, true, 42), (95, true, 70), (96, false, 327), (98, false, 187)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t3_sparse0)
    (cert := [(3, true, 5), (16, true, 5), (17, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (35, true, 2), (41, true, 2), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 2), (58, true, 2), (63, true, 3), (65, true, 1), (70, true, 2), (71, true, 1), (72, true, 1), (75, true, 2), (76, true, 2), (79, true, 1), (82, true, 3), (90, true, 1), (98, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t3_sparse0)
    (cert := [(37, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (96, false, 1), (97, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t3_sparse0)
    (cert := [(3, true, 6), (11, true, 6), (15, true, 6), (17, true, 2), (19, true, 2), (24, true, 2), (26, true, 2), (35, true, 2), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 2), (51, true, 2), (60, true, 2), (63, true, 4), (68, true, 2), (73, true, 2), (75, true, 2), (78, true, 2), (80, true, 4), (90, true, 1), (96, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
