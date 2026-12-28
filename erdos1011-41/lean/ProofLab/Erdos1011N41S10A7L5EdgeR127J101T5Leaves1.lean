import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse1)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (8, true, 180), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 340), (20, true, 32), (21, true, 8), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 5), (28, true, 20), (29, true, 20), (30, true, 160), (31, true, 160), (33, true, 4), (34, true, 36), (35, true, 40), (37, true, 40), (38, true, 5), (39, true, 4), (40, true, 36), (42, true, 40), (44, true, 40), (45, true, 5), (46, true, 16), (47, true, 32), (50, true, 28), (51, true, 36), (53, true, 80), (54, true, 20), (55, true, 20), (57, true, 80), (58, true, 20), (59, true, 20), (60, true, 5), (62, true, 5), (64, true, 5), (65, true, 5), (67, true, 20), (68, true, 5), (69, true, 20), (70, true, 5), (71, true, 15), (75, true, 20), (76, true, 20), (80, true, 20), (81, true, 20), (82, false, 160), (83, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 5 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse1)
    (cert := [(0, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 16), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 4), (23, true, 4), (25, true, 4), (26, true, 3), (27, true, 8), (28, true, 8), (29, true, 8), (32, true, 8), (33, true, 4), (35, true, 4), (36, true, 4), (38, true, 3), (40, true, 4), (41, true, 4), (43, true, 4), (45, true, 3), (47, true, 4), (48, true, 4), (49, true, 4), (52, true, 8), (53, true, 4), (56, true, 4), (57, true, 8), (61, true, 3), (62, true, 3), (63, true, 1), (64, true, 2), (65, true, 2), (66, true, 1), (67, true, 7), (69, true, 4), (72, true, 3), (73, true, 1), (74, true, 8), (75, true, 8), (76, true, 8), (78, false, 8), (80, true, 8), (81, true, 8), (83, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
