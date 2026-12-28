import ProofLab.Erdos1011N41S10A5L5R239J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse3)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 9), (13, true, 2), (14, true, 16), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 108), (23, true, 18), (25, true, 18), (27, true, 14), (28, true, 4), (29, true, 18), (30, true, 18), (31, true, 4), (32, true, 20), (33, true, 6), (34, true, 6), (36, true, 18), (38, true, 18), (41, true, 18), (42, true, 18), (45, true, 18), (46, true, 18), (49, true, 18), (51, true, 16), (52, true, 2), (53, true, 20), (54, true, 14), (55, true, 2), (56, true, 2), (57, true, 20), (58, true, 9), (61, true, 9), (62, true, 9), (63, true, 9), (64, true, 18), (65, true, 18), (66, true, 18), (67, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse3)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 99), (3, true, 99), (4, true, 99), (5, true, 99), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 99), (13, true, 22), (14, true, 176), (15, true, 72), (16, true, 72), (17, true, 198), (18, true, 198), (19, true, 198), (20, true, 198), (22, true, 198), (24, true, 72), (26, true, 72), (27, true, 154), (28, true, 44), (29, true, 198), (30, true, 198), (31, true, 44), (32, true, 220), (33, true, 66), (34, true, 66), (35, true, 72), (37, true, 72), (39, true, 18), (40, true, 54), (42, true, 72), (43, true, 36), (44, true, 36), (47, true, 72), (48, true, 18), (50, true, 54), (51, true, 176), (52, true, 22), (53, true, 220), (54, true, 154), (55, true, 22), (56, true, 22), (57, true, 220), (59, true, 72), (60, true, 27), (61, true, 99), (62, true, 99), (63, true, 99), (64, true, 198), (65, true, 198), (66, true, 198), (67, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
