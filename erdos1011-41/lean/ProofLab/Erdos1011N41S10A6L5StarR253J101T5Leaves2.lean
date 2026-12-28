import ProofLab.Erdos1011N41S10A6L5StarR253J101T5Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t5_sparse2)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (6, true, 10), (7, true, 14), (8, true, 7), (9, true, 7), (10, true, 7), (11, true, 14), (12, true, 14), (13, true, 7), (15, true, 8), (16, true, 6), (17, true, 14), (19, true, 7), (20, true, 7), (21, true, 4), (23, true, 7), (24, true, 7), (26, true, 7), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (35, true, 4), (36, true, 7), (37, true, 7), (41, true, 14), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 14), (47, true, 4), (48, true, 4), (51, true, 2), (52, true, 2), (54, true, 4), (57, true, 4), (59, true, 14), (60, true, 4), (61, true, 7), (63, true, 14), (64, true, 7), (66, true, 4), (67, true, 3), (68, true, 14), (69, true, 14), (70, true, 4), (72, true, 14), (73, true, 14), (74, true, 28), (77, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t5_sparse2)
    (cert := [(2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (7, true, 6), (8, true, 14), (9, true, 14), (12, true, 14), (14, true, 14), (17, true, 14), (18, true, 7), (20, true, 7), (22, true, 8), (23, true, 7), (25, true, 7), (27, true, 7), (28, true, 14), (29, true, 7), (32, true, 14), (33, true, 7), (34, true, 14), (35, true, 8), (36, true, 7), (38, true, 7), (39, true, 7), (40, true, 14), (43, true, 7), (44, true, 14), (46, true, 7), (47, true, 8), (49, true, 4), (50, true, 4), (51, true, 6), (53, true, 2), (55, true, 8), (56, true, 6), (57, true, 2), (58, true, 14), (59, true, 8), (61, true, 7), (62, true, 7), (63, true, 14), (65, true, 4), (67, true, 3), (69, true, 14), (70, true, 14), (71, true, 8), (72, true, 14), (73, true, 14), (74, true, 21), (76, true, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
