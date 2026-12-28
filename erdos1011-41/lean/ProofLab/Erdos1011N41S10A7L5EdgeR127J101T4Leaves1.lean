import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse1)
    (cert := [(10, true, 1), (38, true, 1), (41, true, 1), (42, true, 1), (97, false, 1), (98, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse1)
    (cert := [(0, true, 256), (1, true, 232), (2, true, 256), (3, true, 232), (4, true, 4060), (5, true, 24), (6, true, 348), (7, true, 256), (8, true, 256), (9, true, 256), (10, true, 4084), (11, true, 256), (12, true, 256), (13, true, 256), (14, true, 24), (15, true, 24), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 24), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 8), (25, true, 16), (26, true, 125), (27, true, 125), (28, true, 24), (29, true, 125), (30, true, 16), (31, true, 8), (32, true, 24), (33, true, 116), (34, true, 232), (35, true, 232), (36, true, 24), (37, true, 24), (39, true, 4084), (40, true, 3516), (43, true, 3828), (44, true, 24), (45, true, 125), (46, true, 125), (47, true, 24), (48, true, 125), (49, true, 24), (50, true, 580), (51, true, 24), (52, true, 125), (53, true, 107), (54, true, 18), (55, true, 24), (56, true, 125), (57, true, 24), (58, true, 24), (59, true, 580), (60, true, 24), (61, true, 107), (62, true, 107), (63, true, 107), (64, true, 146), (65, true, 238), (66, true, 232), (67, true, 107), (68, true, 110), (69, true, 256), (70, true, 24), (71, true, 131), (72, true, 6), (73, true, 568), (74, true, 580), (75, true, 24), (76, true, 580), (77, true, 24), (78, true, 232), (79, true, 116), (80, true, 232), (81, true, 580), (82, true, 1160), (83, true, 24), (84, true, 125), (85, true, 165), (86, true, 232), (87, true, 4060), (88, true, 232), (89, true, 232), (90, true, 24), (91, false, 24), (92, false, 24), (95, false, 24), (96, false, 3828), (97, true, 7600)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
