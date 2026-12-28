import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 12), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 16), (14, true, 8), (15, true, 8), (16, true, 140), (18, true, 8), (20, true, 3), (21, true, 3), (23, true, 3), (24, true, 8), (25, true, 8), (26, true, 4), (28, true, 8), (29, true, 132), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 20), (38, true, 3), (40, true, 3), (41, true, 3), (43, true, 20), (45, true, 8), (46, true, 5), (47, true, 5), (48, true, 5), (50, true, 2), (51, true, 8), (52, true, 5), (53, true, 3), (54, true, 5), (55, true, 8), (56, true, 2), (57, true, 13), (58, true, 20), (60, true, 20), (64, true, 20), (65, true, 4), (66, true, 8), (67, true, 8), (68, true, 40), (70, true, 3), (71, true, 7), (72, true, 8), (73, true, 132), (74, true, 8), (75, true, 8), (78, false, 8), (80, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 2), (15, true, 2), (16, true, 28), (17, true, 2), (19, true, 1), (21, true, 1), (22, true, 1), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 26), (32, true, 1), (34, true, 1), (35, true, 1), (37, true, 4), (38, true, 1), (39, true, 1), (42, true, 1), (44, true, 4), (45, true, 1), (46, true, 2), (49, true, 2), (51, true, 1), (52, true, 2), (53, true, 2), (55, true, 1), (56, true, 2), (57, true, 2), (59, true, 4), (61, true, 4), (62, true, 2), (63, true, 2), (67, true, 4), (69, true, 8), (70, true, 1), (71, true, 1), (72, true, 2), (74, true, 2), (75, true, 28), (76, true, 2), (78, false, 2), (80, true, 2), (81, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
