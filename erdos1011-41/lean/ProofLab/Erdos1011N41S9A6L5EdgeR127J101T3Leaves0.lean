import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 576), (1, true, 516), (3, true, 188), (4, true, 418), (6, true, 128), (7, true, 30), (8, true, 546), (9, true, 448), (10, true, 546), (11, true, 176), (12, true, 576), (13, true, 576), (14, true, 576), (15, true, 576), (16, true, 576), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 194), (21, true, 194), (22, true, 30), (23, true, 194), (24, true, 30), (25, true, 30), (26, true, 546), (27, true, 176), (28, true, 22), (29, true, 8), (30, true, 3786), (32, true, 194), (34, true, 194), (35, true, 30), (36, true, 194), (37, true, 30), (38, true, 30), (39, true, 722), (41, true, 30), (42, true, 352), (43, true, 352), (44, true, 212), (45, true, 352), (46, true, 352), (47, true, 212), (48, true, 30), (50, true, 388), (51, true, 382), (52, true, 382), (53, true, 152), (54, true, 388), (55, true, 722), (57, true, 30), (58, true, 722), (60, true, 30), (62, true, 722), (63, true, 370), (64, true, 352), (65, true, 1444), (67, true, 224), (68, true, 194), (69, true, 194), (70, true, 167), (71, true, 546), (72, true, 30), (73, true, 128), (74, true, 546), (75, true, 546), (76, true, 30), (77, false, 3786)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 5), (2, true, 5), (4, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (20, true, 5), (21, true, 5), (23, true, 5), (27, true, 10), (31, true, 10), (32, true, 5), (33, true, 55), (34, true, 5), (36, true, 5), (40, true, 10), (42, true, 6), (43, true, 6), (44, true, 3), (45, true, 6), (46, true, 6), (47, true, 3), (49, true, 1), (50, true, 11), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 10), (56, true, 10), (59, true, 10), (61, true, 10), (64, true, 10), (66, true, 20), (67, true, 5), (68, true, 5), (69, true, 5), (71, true, 10), (72, true, 10), (75, true, 10), (77, true, 10), (78, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
