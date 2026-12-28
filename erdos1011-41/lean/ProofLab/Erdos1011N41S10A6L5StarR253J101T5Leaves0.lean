import ProofLab.Erdos1011N41S10A6L5StarR253J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t5_sparse0)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 9), (4, true, 21), (5, true, 21), (6, true, 21), (8, true, 21), (9, true, 21), (10, true, 18), (11, true, 3), (13, true, 42), (14, true, 21), (15, true, 21), (18, true, 12), (19, true, 28), (20, true, 14), (21, true, 42), (22, true, 168), (24, true, 42), (26, true, 12), (28, true, 21), (29, true, 21), (30, true, 42), (31, true, 7), (32, true, 28), (33, true, 49), (37, true, 42), (40, true, 84), (41, true, 9), (42, true, 3), (43, true, 12), (46, true, 9), (47, true, 3), (49, true, 12), (50, true, 12), (51, true, 21), (52, true, 9), (54, true, 15), (55, true, 9), (56, true, 35), (57, true, 7), (59, true, 49), (61, true, 35), (62, true, 28), (63, true, 49), (64, true, 7), (65, true, 14), (66, true, 21), (67, true, 21), (68, true, 6), (69, true, 15), (72, true, 21), (73, true, 21), (75, true, 12), (76, true, 21), (78, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 5 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t5_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (4, true, 96), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (12, true, 4), (13, true, 5), (14, true, 5), (16, true, 4), (17, true, 8), (18, true, 4), (19, true, 2), (20, true, 3), (21, true, 5), (23, true, 76), (24, true, 5), (25, true, 88), (27, true, 16), (28, true, 5), (30, true, 5), (31, true, 3), (32, true, 4), (33, true, 8), (34, true, 3), (35, true, 3), (36, true, 5), (38, true, 3), (39, true, 3), (40, true, 15), (41, true, 16), (44, true, 16), (45, true, 4), (46, true, 8), (47, true, 4), (48, true, 8), (49, true, 8), (50, true, 16), (53, true, 32), (56, true, 5), (58, true, 1), (59, true, 8), (60, true, 4), (61, true, 8), (70, true, 5), (71, true, 3), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, false, 88), (78, true, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
