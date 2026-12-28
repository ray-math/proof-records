import ProofLab.Erdos1011N41S8L5R125J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse4)
    (cert := [(0, true, 28), (1, true, 26), (3, true, 26), (4, true, 26), (5, true, 2), (6, true, 2), (7, true, 26), (8, true, 26), (9, true, 2), (10, true, 26), (11, true, 26), (12, true, 104), (14, true, 26), (15, true, 2), (16, true, 26), (17, true, 2), (18, true, 28), (19, true, 2), (21, true, 26), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 26), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 26), (33, true, 26), (34, true, 26), (36, true, 52), (38, true, 2), (39, true, 22), (40, true, 6), (41, true, 10), (42, true, 18), (43, true, 26), (44, true, 26), (45, true, 13), (46, true, 28), (47, true, 28), (48, true, 2), (49, true, 28), (50, true, 28), (51, true, 26), (52, true, 2), (53, true, 26), (54, true, 26), (55, true, 26), (56, false, 104)])
    (bcert := [(238, false, 52), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse4)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (18, true, 2), (20, true, 10), (22, true, 2), (27, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 4), (39, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 1), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, false, 10)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
