import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 10), (15, true, 2), (16, true, 10), (17, true, 2), (18, true, 10), (19, true, 2), (20, true, 1), (22, true, 1), (24, true, 1), (26, true, 2), (29, true, 2), (30, true, 10), (31, true, 2), (35, true, 1), (36, true, 1), (38, true, 1), (39, true, 8), (42, true, 2), (45, true, 1), (46, true, 1), (49, true, 1), (50, true, 2), (51, true, 1), (52, true, 2), (56, true, 1), (57, true, 2), (59, true, 1), (60, true, 2), (62, true, 2), (64, true, 2), (66, true, 2), (68, true, 2), (71, true, 4), (73, true, 1), (74, true, 2), (75, true, 8), (76, true, 2), (77, true, 2), (78, true, 2), (82, false, 8), (83, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse3)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 1), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 6), (14, true, 3), (15, true, 3), (16, true, 26), (17, true, 3), (21, true, 2), (23, true, 2), (24, true, 1), (25, true, 1), (27, true, 3), (28, true, 1), (32, true, 3), (33, true, 23), (34, true, 2), (36, true, 2), (37, true, 2), (40, true, 2), (41, true, 3), (43, true, 4), (44, true, 1), (45, true, 1), (47, true, 2), (48, true, 2), (50, true, 4), (51, true, 1), (53, true, 2), (54, true, 3), (55, true, 1), (56, true, 1), (57, true, 3), (58, true, 1), (61, true, 6), (63, true, 4), (65, true, 4), (66, true, 1), (67, true, 3), (69, true, 2), (70, true, 2), (72, true, 8), (73, true, 2), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 23), (82, true, 5), (86, false, 3), (87, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
