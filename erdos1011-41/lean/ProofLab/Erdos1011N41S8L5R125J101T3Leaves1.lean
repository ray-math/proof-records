import ProofLab.Erdos1011N41S8L5R125J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse1)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 22), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 20), (9, true, 2), (14, true, 2), (15, true, 8), (16, true, 2), (17, true, 4), (18, true, 2), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 6), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (37, true, 2), (38, true, 4), (39, true, 2), (40, true, 2), (42, true, 2), (43, true, 4), (45, true, 4), (46, true, 1), (47, true, 4), (48, true, 4), (49, true, 2), (50, true, 24), (51, true, 4), (52, true, 2), (53, true, 2), (54, false, 8), (55, false, 20), (56, false, 6), (58, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 8), (16, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (29, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (38, true, 4), (39, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (46, true, 1), (47, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, false, 8), (57, true, 8)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
