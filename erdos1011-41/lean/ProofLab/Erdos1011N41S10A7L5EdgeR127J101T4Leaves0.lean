import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 12), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 16), (13, true, 8), (14, true, 8), (15, true, 140), (16, true, 8), (18, true, 3), (19, true, 3), (20, true, 3), (22, true, 8), (23, true, 8), (24, true, 4), (25, true, 8), (26, true, 132), (28, true, 3), (29, true, 3), (30, true, 3), (33, true, 20), (35, true, 3), (37, true, 3), (38, true, 3), (40, true, 20), (42, true, 5), (43, true, 2), (44, true, 8), (45, true, 8), (46, true, 5), (47, true, 5), (48, true, 8), (49, true, 5), (50, true, 2), (51, true, 5), (52, true, 16), (54, true, 20), (57, true, 20), (59, true, 20), (60, true, 4), (61, true, 8), (62, true, 8), (64, true, 40), (65, true, 3), (66, true, 7), (67, true, 8), (68, true, 140), (69, true, 8), (76, false, 8), (78, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 6), (13, true, 24), (14, true, 3), (15, true, 24), (16, true, 3), (17, true, 21), (18, true, 2), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 4), (25, true, 3), (27, true, 24), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 21), (32, true, 2), (34, true, 2), (35, true, 1), (36, true, 1), (37, true, 2), (38, true, 2), (39, true, 3), (41, true, 1), (42, true, 1), (44, true, 2), (45, true, 3), (46, true, 1), (47, true, 1), (48, true, 3), (49, true, 1), (52, true, 6), (53, true, 2), (55, true, 2), (56, true, 4), (58, true, 4), (60, true, 1), (61, true, 3), (63, true, 8), (65, true, 2), (67, true, 3), (68, true, 24), (69, true, 3), (73, false, 21), (76, false, 3), (78, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
