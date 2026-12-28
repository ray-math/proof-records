import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse9)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (23, true, 1), (24, true, 1), (25, true, 14), (29, true, 2), (34, true, 2), (37, true, 2), (38, true, 1), (39, true, 1), (41, true, 2), (43, true, 1), (44, true, 1), (45, true, 4), (49, true, 1), (50, true, 1), (53, true, 1), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (60, true, 2), (61, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse9)
    (cert := [(0, true, 10), (1, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (11, true, 3), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 10), (17, true, 3), (18, true, 10), (20, true, 3), (21, true, 10), (22, true, 3), (23, true, 10), (24, true, 10), (26, true, 10), (27, true, 64), (28, true, 3), (30, true, 10), (31, true, 3), (32, true, 3), (33, true, 3), (35, true, 10), (36, true, 10), (38, true, 4), (39, true, 4), (40, true, 5), (42, true, 10), (43, true, 10), (46, true, 20), (47, true, 3), (48, true, 6), (49, true, 7), (51, true, 1), (52, true, 2), (53, true, 7), (54, true, 6), (55, true, 3), (56, true, 2), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 20), (61, true, 10), (62, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
