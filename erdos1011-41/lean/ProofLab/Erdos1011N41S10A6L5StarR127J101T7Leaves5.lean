import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse5)
    (cert := [(0, true, 117), (1, true, 117), (2, true, 117), (3, true, 117), (4, true, 117), (5, true, 117), (6, true, 117), (7, true, 117), (8, true, 13), (9, true, 68), (10, true, 49), (11, true, 117), (12, true, 34), (13, true, 34), (14, true, 65), (15, true, 52), (16, true, 13), (17, true, 13), (18, true, 52), (19, true, 34), (20, true, 19), (21, true, 15), (22, true, 2), (23, true, 32), (24, true, 34), (25, true, 66), (26, true, 83), (27, true, 15), (28, true, 1160), (31, true, 117), (32, true, 117), (33, true, 1277), (34, true, 34), (35, true, 65), (36, true, 65), (37, true, 65), (38, true, 34), (39, true, 34), (40, true, 34), (41, true, 34), (42, true, 164), (43, true, 65), (44, true, 65), (45, true, 65), (46, true, 34), (47, true, 34), (48, true, 34), (49, true, 34), (50, true, 164), (51, true, 117), (52, true, 52), (53, true, 26), (54, true, 34), (55, true, 52), (56, true, 26), (57, true, 117), (58, true, 39), (59, true, 117), (60, true, 13), (61, true, 26), (62, true, 34), (63, true, 34), (64, true, 164), (65, true, 34), (66, true, 34), (67, true, 164), (68, true, 34), (69, true, 81), (70, true, 83), (71, true, 164), (72, true, 34), (73, true, 31), (74, true, 117), (75, true, 117), (76, true, 1277), (77, true, 117), (78, false, 1160), (80, true, 1511)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse5)
    (cert := [(28, true, 1), (29, true, 1), (30, true, 1), (76, true, 1), (78, false, 1), (79, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
