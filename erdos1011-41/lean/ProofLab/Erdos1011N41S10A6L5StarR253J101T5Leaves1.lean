import ProofLab.Erdos1011N41S10A6L5StarR253J101T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t5_sparse1)
    (cert := [(0, true, 12), (2, true, 12), (4, true, 12), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 12), (10, true, 12), (11, true, 6), (12, true, 12), (13, true, 12), (15, true, 12), (16, true, 12), (17, true, 5), (18, true, 5), (20, true, 12), (22, true, 12), (23, true, 5), (25, true, 5), (26, true, 5), (28, true, 12), (29, true, 156), (33, true, 24), (34, true, 5), (36, true, 5), (37, true, 7), (39, true, 12), (40, true, 7), (41, true, 3), (42, true, 2), (44, true, 3), (45, true, 7), (47, true, 10), (48, true, 12), (50, true, 24), (51, true, 12), (52, true, 12), (54, true, 24), (55, true, 12), (56, true, 12), (58, true, 24), (61, true, 48), (62, true, 5), (63, true, 12), (64, true, 2), (65, true, 2), (66, true, 12), (67, true, 1), (68, true, 5), (69, true, 7), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 12), (74, true, 12), (76, true, 12), (77, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t5_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 4), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 4), (17, true, 2), (19, true, 2), (20, true, 4), (21, true, 2), (23, true, 2), (24, true, 2), (27, true, 2), (28, true, 4), (30, true, 36), (31, true, 32), (32, true, 6), (34, true, 2), (35, true, 2), (38, true, 2), (39, true, 2), (40, true, 4), (43, true, 2), (45, true, 4), (46, true, 2), (47, true, 2), (49, true, 6), (51, true, 6), (53, true, 6), (55, true, 4), (56, true, 2), (57, true, 2), (59, true, 4), (60, true, 12), (62, true, 2), (66, true, 4), (67, true, 4), (68, true, 2), (69, true, 1), (70, true, 36), (71, true, 4), (72, true, 4), (73, true, 2), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 36), (79, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
