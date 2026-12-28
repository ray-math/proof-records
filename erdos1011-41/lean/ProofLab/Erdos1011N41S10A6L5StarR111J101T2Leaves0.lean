import ProofLab.Erdos1011N41S10A6L5StarR111J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R111J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R111J101t2_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 2), (10, true, 6), (11, true, 6), (12, true, 4), (14, true, 6), (16, true, 6), (17, true, 3), (19, true, 4), (20, true, 6), (21, true, 6), (22, true, 2), (23, true, 2), (24, true, 3), (26, true, 1), (27, true, 6), (28, true, 96), (30, true, 2), (31, true, 2), (32, true, 6), (34, true, 10), (36, true, 10), (37, true, 6), (38, true, 4), (41, true, 10), (43, true, 10), (44, true, 4), (45, true, 6), (47, true, 4), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 2), (52, true, 6), (53, true, 4), (54, true, 6), (55, true, 1), (56, true, 6), (57, true, 3), (59, true, 10), (62, true, 10), (64, true, 10), (66, true, 10), (68, true, 10), (69, true, 5), (71, true, 6), (72, true, 6), (73, true, 6), (76, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R111J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R111J101t2_sparse0)
    (cert := [(0, true, 78), (1, true, 78), (2, true, 48), (3, true, 10), (4, true, 20), (5, true, 78), (6, true, 78), (7, true, 78), (8, true, 20), (9, true, 54), (10, true, 78), (11, true, 78), (12, true, 52), (13, true, 34), (15, true, 78), (18, true, 44), (19, true, 52), (20, true, 78), (21, true, 34), (24, true, 24), (25, true, 10), (29, true, 78), (30, true, 26), (31, true, 26), (32, true, 78), (33, true, 34), (35, true, 34), (37, true, 78), (38, true, 52), (39, true, 24), (40, true, 10), (42, true, 34), (44, true, 52), (45, true, 78), (46, true, 48), (47, true, 4), (48, true, 78), (49, true, 78), (50, true, 78), (51, true, 26), (52, true, 78), (54, true, 34), (56, true, 34), (58, true, 34), (60, true, 24), (61, true, 10), (63, true, 34), (65, true, 34), (67, true, 34), (69, true, 17), (70, true, 48), (71, true, 78), (72, true, 78), (73, true, 78), (74, true, 30), (76, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
