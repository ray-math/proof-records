import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse2)
    (cert := [(0, true, 1), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 1), (18, true, 2), (19, true, 1), (20, true, 2), (21, true, 1), (22, true, 1), (24, true, 1), (25, true, 2), (26, true, 1), (27, true, 4), (30, true, 1), (31, true, 2), (32, true, 1), (33, true, 1), (34, true, 1), (36, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 3), (49, true, 1), (50, true, 1), (53, true, 1), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 1), (63, false, 2), (64, false, 2), (65, true, 2), (66, true, 2), (67, true, 1), (68, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse2)
    (cert := [(0, true, 3), (1, true, 1), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 1), (6, true, 5), (7, true, 5), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 1), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 6), (17, true, 3), (18, true, 6), (19, true, 3), (20, true, 6), (21, true, 3), (23, true, 3), (24, true, 3), (25, true, 6), (26, true, 3), (28, true, 13), (29, true, 13), (30, true, 9), (34, true, 9), (35, true, 4), (37, true, 2), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 5), (47, true, 4), (48, true, 10), (49, true, 6), (51, true, 1), (52, true, 2), (54, true, 6), (55, true, 3), (56, true, 3), (57, true, 5), (58, true, 6), (59, true, 6), (60, true, 5), (61, true, 5), (62, true, 3), (63, false, 16), (64, false, 6), (65, true, 6), (66, true, 6), (67, true, 3), (68, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
