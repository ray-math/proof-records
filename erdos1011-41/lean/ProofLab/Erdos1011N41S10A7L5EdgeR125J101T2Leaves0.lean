import ProofLab.Erdos1011N41S10A7L5EdgeR125J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 125 101 2 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 125 101 2 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R125J101t2_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 60), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 700), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 18), (19, true, 18), (20, true, 40), (21, true, 40), (22, true, 20), (23, true, 660), (26, true, 18), (27, true, 14), (28, true, 4), (29, true, 100), (31, true, 18), (32, true, 18), (33, true, 100), (35, true, 18), (36, true, 22), (37, true, 30), (38, true, 40), (39, true, 22), (40, true, 4), (42, true, 18), (43, true, 26), (44, true, 12), (45, true, 40), (46, true, 40), (48, true, 100), (50, true, 100), (52, true, 100), (53, true, 40), (54, true, 40), (55, true, 10), (56, true, 10), (57, true, 20), (58, true, 40), (59, true, 40), (60, true, 200), (63, true, 9), (66, true, 41), (67, true, 40), (68, true, 700), (69, true, 40), (70, true, 40), (71, true, 40), (73, false, 660)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 125 101 2 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 125 101 2 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R125J101t2_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 10), (4, true, 20), (5, true, 20), (6, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 16), (19, true, 16), (20, true, 10), (24, true, 20), (25, true, 12), (26, true, 4), (27, true, 16), (30, true, 10), (31, true, 16), (32, true, 16), (34, true, 10), (35, true, 16), (36, true, 4), (37, true, 20), (38, true, 8), (39, true, 4), (41, true, 12), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 20), (46, true, 8), (47, true, 10), (49, true, 10), (51, true, 10), (54, true, 10), (59, true, 10), (61, true, 10), (62, true, 20), (63, true, 5), (64, true, 1), (65, true, 4), (67, true, 20), (68, true, 20), (70, true, 10), (71, true, 20), (73, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
