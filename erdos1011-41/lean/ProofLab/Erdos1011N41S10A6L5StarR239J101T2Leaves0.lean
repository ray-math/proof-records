import ProofLab.Erdos1011N41S10A6L5StarR239J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse0)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (5, true, 20), (6, true, 10), (8, true, 10), (9, true, 300), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 40), (14, true, 20), (15, true, 5), (17, true, 5), (18, true, 15), (19, true, 24), (20, true, 24), (21, true, 12), (22, true, 20), (23, true, 20), (24, true, 24), (25, true, 12), (26, true, 24), (27, true, 4), (28, true, 4), (31, true, 60), (32, true, 280), (35, true, 20), (36, true, 20), (37, true, 70), (38, true, 30), (39, true, 30), (40, true, 60), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 30), (46, true, 90), (47, true, 20), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 20), (55, true, 80), (56, true, 15), (57, true, 5), (59, true, 80), (62, true, 60), (64, true, 120), (67, true, 60), (68, true, 10), (69, true, 20), (71, true, 20), (72, true, 20), (73, true, 10), (74, true, 20), (75, true, 20), (77, false, 70), (78, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse0)
    (cert := [(0, true, 2), (2, true, 4), (3, true, 2), (4, true, 2), (5, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 2), (16, true, 4), (18, true, 3), (20, true, 4), (21, true, 2), (25, true, 2), (26, true, 4), (29, true, 4), (30, true, 2), (33, true, 4), (34, true, 4), (37, true, 14), (39, true, 6), (40, true, 4), (41, true, 2), (42, true, 2), (43, true, 4), (45, true, 12), (53, true, 2), (54, true, 4), (58, true, 4), (60, true, 1), (61, true, 1), (62, true, 6), (63, true, 4), (65, true, 6), (66, true, 2), (67, true, 6), (69, true, 3), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (77, false, 14), (78, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
