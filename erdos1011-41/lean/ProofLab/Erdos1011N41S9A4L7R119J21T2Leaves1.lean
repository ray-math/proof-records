import ProofLab.Erdos1011N41S9A4L7R119J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t2_sparse1)
    (cert := [(0, true, 24), (1, true, 24), (4, true, 31), (5, true, 4), (6, true, 24), (7, true, 3), (8, true, 21), (9, true, 4), (10, true, 20), (12, true, 31), (13, true, 21), (14, true, 24), (16, true, 31), (17, true, 7), (18, true, 8), (19, true, 10), (21, true, 8), (22, true, 24), (24, true, 10), (25, true, 10), (27, true, 24), (28, true, 24), (29, true, 10), (31, true, 145), (33, true, 32), (34, true, 10), (36, true, 10), (38, true, 10), (41, true, 8), (42, true, 24), (43, true, 24), (44, true, 8), (45, true, 11), (46, true, 31), (47, true, 32), (48, true, 32), (49, true, 10), (50, true, 11), (51, true, 31), (52, true, 10), (54, true, 4), (56, true, 14), (57, true, 24), (59, true, 10), (60, true, 6), (61, true, 24), (62, true, 24), (63, true, 24), (64, true, 24), (65, false, 145)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t2_sparse1)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (7, true, 16), (9, true, 16), (11, true, 16), (12, true, 114), (14, true, 16), (15, true, 16), (18, true, 6), (19, true, 14), (20, true, 8), (23, true, 98), (26, true, 22), (27, true, 16), (28, true, 16), (29, true, 12), (30, true, 10), (32, true, 16), (34, true, 6), (35, true, 16), (36, true, 16), (37, true, 6), (38, true, 2), (39, true, 4), (40, true, 16), (46, true, 44), (49, true, 22), (50, true, 44), (52, true, 12), (53, true, 10), (55, true, 40), (56, true, 4), (58, true, 11), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 16), (66, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
