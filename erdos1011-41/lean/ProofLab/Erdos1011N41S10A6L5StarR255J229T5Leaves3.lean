import ProofLab.Erdos1011N41S10A6L5StarR255J229T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t5_sparse3)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (12, true, 35), (13, true, 35), (14, true, 35), (15, true, 40), (16, true, 20), (17, true, 70), (18, true, 35), (19, true, 70), (20, true, 35), (22, true, 35), (23, true, 70), (24, true, 70), (25, true, 60), (26, true, 42), (27, true, 42), (28, true, 21), (29, true, 35), (30, true, 35), (31, true, 35), (33, true, 70), (34, true, 42), (35, true, 42), (36, true, 21), (37, true, 7), (38, true, 77), (39, true, 30), (40, true, 20), (41, true, 10), (44, true, 60), (45, true, 50), (47, true, 10), (49, true, 60), (50, true, 10), (51, true, 50), (52, true, 25), (53, true, 10), (54, true, 70), (57, true, 70), (58, true, 70), (59, true, 70), (60, true, 70), (61, true, 70), (64, true, 70), (65, true, 70), (67, true, 70), (69, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t5_sparse3)
    (cert := [(0, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 10), (17, true, 10), (18, true, 5), (19, true, 10), (20, true, 5), (21, true, 10), (22, true, 5), (25, true, 10), (26, true, 6), (27, true, 6), (28, true, 3), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (38, true, 10), (41, true, 5), (42, true, 5), (43, true, 10), (46, true, 10), (48, true, 10), (51, true, 10), (52, true, 5), (54, true, 10), (55, true, 10), (56, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (64, true, 10), (65, true, 10), (66, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
