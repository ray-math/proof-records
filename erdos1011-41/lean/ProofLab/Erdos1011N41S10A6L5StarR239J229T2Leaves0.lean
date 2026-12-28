import ProofLab.Erdos1011N41S10A6L5StarR239J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(844, (1 : Int))], some (1 : Int), none⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(844, (1 : Int))], some (1 : Int), none⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J229t2_sparse0)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (6, true, 5), (7, true, 5), (9, true, 4), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 1), (15, true, 5), (18, true, 5), (19, true, 3), (23, true, 1), (25, true, 5), (26, true, 5), (27, true, 1), (28, true, 5), (29, true, 1), (32, true, 4), (33, true, 2), (35, true, 58), (40, true, 1), (41, true, 5), (43, true, 6), (45, true, 3), (46, true, 3), (47, true, 5), (48, true, 1), (50, true, 5), (51, true, 5), (52, true, 2), (54, true, 5), (55, true, 1), (57, true, 5), (58, true, 1), (61, true, 6), (63, true, 6), (65, true, 6), (69, true, 6), (71, true, 6), (73, true, 6), (75, true, 6), (78, true, 3), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 5), (101, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(844, (1 : Int))], some (1 : Int), none⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(844, (1 : Int))], some (1 : Int), none⟩, ⟨[(852, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J229t2_sparse0)
    (cert := [(0, true, 96), (1, true, 234), (2, true, 234), (3, true, 234), (4, true, 138), (5, true, 96), (6, true, 234), (7, true, 234), (8, true, 104), (9, true, 164), (10, true, 234), (11, true, 234), (12, true, 1040), (13, true, 26), (14, true, 234), (16, true, 186), (17, true, 48), (20, true, 130), (21, true, 130), (22, true, 130), (23, true, 104), (24, true, 52), (25, true, 234), (26, true, 62), (28, true, 62), (30, true, 130), (31, true, 130), (34, true, 390), (36, true, 1846), (37, true, 806), (38, true, 806), (39, true, 62), (42, true, 62), (44, true, 52), (45, true, 104), (46, true, 234), (48, true, 390), (49, true, 260), (51, true, 650), (53, true, 62), (56, true, 62), (59, true, 48), (60, true, 14), (62, true, 62), (64, true, 62), (66, true, 6), (67, true, 8), (68, true, 48), (70, true, 62), (72, true, 62), (74, true, 62), (76, true, 31), (77, true, 99), (79, true, 234), (80, true, 234), (81, true, 234), (82, true, 234), (83, true, 234), (84, true, 234), (85, true, 234), (92, false, 806), (93, false, 806), (101, true, 1846)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
