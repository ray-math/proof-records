import ProofLab.Erdos1011N41S10A6L5StarR239J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 2), (26, true, 26), (31, true, 2), (33, true, 2), (36, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (55, true, 2), (56, true, 2), (59, true, 4), (61, true, 2), (63, true, 4), (64, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (70, true, 1), (72, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (79, false, 4), (80, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 28), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 8), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (19, true, 10), (20, true, 6), (22, true, 6), (23, true, 10), (24, true, 18), (25, true, 10), (27, true, 86), (28, true, 36), (29, true, 40), (30, true, 6), (32, true, 6), (34, true, 28), (35, true, 10), (37, true, 10), (38, true, 10), (40, true, 2), (41, true, 8), (44, true, 10), (45, true, 10), (46, true, 6), (48, true, 6), (50, true, 6), (51, true, 2), (52, true, 4), (53, true, 4), (54, true, 2), (57, true, 6), (58, true, 16), (60, true, 6), (62, true, 16), (64, true, 10), (65, true, 20), (69, true, 10), (70, true, 3), (71, true, 2), (72, true, 46), (74, true, 10), (75, true, 10), (76, true, 10), (78, true, 38), (79, false, 18), (80, true, 86), (81, false, 36), (83, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
