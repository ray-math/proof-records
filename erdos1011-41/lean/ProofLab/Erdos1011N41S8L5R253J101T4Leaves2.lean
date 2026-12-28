import ProofLab.Erdos1011N41S8L5R253J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J101t4_sparse2)
    (cert := [(0, true, 72), (1, true, 42), (2, true, 10), (3, true, 10), (4, true, 52), (5, true, 52), (6, true, 10), (7, true, 62), (8, true, 52), (10, true, 20), (11, true, 52), (12, true, 52), (15, true, 20), (16, true, 62), (19, true, 12), (21, true, 8), (22, true, 20), (24, true, 62), (27, true, 62), (28, true, 10), (29, true, 52), (30, true, 20), (35, true, 20), (37, true, 20), (38, true, 12), (39, true, 8), (44, true, 20), (45, true, 20), (47, true, 4), (48, true, 16), (49, true, 62), (57, true, 4), (58, true, 16), (59, true, 20), (62, true, 20), (64, true, 31), (65, true, 10), (66, true, 72), (67, true, 72), (68, true, 72), (69, true, 72), (70, true, 10), (71, true, 20), (73, true, 52), (74, false, 20), (75, true, 52)])
    (bcert := [(118, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J101t4_sparse2)
    (cert := [(0, true, 236), (4, true, 164), (5, true, 164), (6, true, 48), (7, true, 195), (8, true, 205), (9, true, 41), (10, true, 31), (12, true, 164), (13, true, 41), (14, true, 31), (17, true, 212), (18, true, 41), (20, true, 31), (23, true, 164), (24, true, 212), (25, true, 41), (26, true, 17), (27, true, 195), (28, true, 7), (29, true, 205), (30, true, 31), (31, true, 41), (32, true, 41), (33, true, 20), (34, true, 21), (35, true, 31), (36, true, 31), (38, true, 31), (40, true, 41), (41, true, 41), (42, true, 41), (43, true, 31), (45, true, 31), (46, true, 13), (47, true, 18), (50, true, 89), (51, true, 123), (52, true, 41), (53, true, 41), (54, true, 11), (55, true, 30), (56, true, 31), (60, true, 9), (61, true, 22), (63, true, 31), (64, true, 106), (65, true, 236), (66, true, 236), (67, true, 236), (68, true, 236), (69, true, 24), (70, true, 164), (71, true, 31), (72, true, 41), (73, true, 164), (74, true, 164)])
    (bcert := [(110, false, 17), (118, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
