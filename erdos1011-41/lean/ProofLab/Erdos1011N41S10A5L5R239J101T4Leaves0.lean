import ProofLab.Erdos1011N41S10A5L5R239J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t4_sparse0)
    (cert := [(0, true, 18), (2, true, 9), (3, true, 18), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 18), (12, true, 18), (13, true, 18), (14, true, 9), (15, true, 10), (16, true, 8), (17, true, 18), (19, true, 18), (20, true, 18), (21, true, 72), (23, true, 18), (24, true, 18), (26, true, 18), (28, true, 18), (29, true, 18), (30, true, 18), (32, true, 20), (33, true, 10), (34, true, 2), (35, true, 4), (37, true, 18), (39, true, 18), (41, true, 18), (42, true, 18), (44, true, 18), (47, true, 18), (50, true, 18), (51, true, 2), (52, true, 16), (53, true, 20), (54, true, 12), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 20), (59, true, 9), (61, true, 9), (62, true, 9), (63, true, 9), (64, true, 18), (65, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t4_sparse0)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 99), (4, true, 99), (5, true, 99), (7, true, 99), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 99), (15, true, 110), (16, true, 88), (17, true, 36), (18, true, 72), (19, true, 108), (20, true, 198), (22, true, 198), (23, true, 198), (25, true, 108), (26, true, 36), (27, true, 72), (28, true, 198), (29, true, 198), (31, true, 198), (32, true, 220), (33, true, 110), (34, true, 22), (35, true, 44), (36, true, 54), (38, true, 54), (39, true, 108), (40, true, 108), (43, true, 108), (45, true, 90), (46, true, 18), (47, true, 108), (48, true, 18), (49, true, 90), (51, true, 22), (52, true, 176), (53, true, 220), (54, true, 132), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 220), (59, true, 54), (60, true, 45), (61, true, 99), (62, true, 99), (63, true, 99), (64, true, 198), (65, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
