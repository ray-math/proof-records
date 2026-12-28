import ProofLab.Erdos1011N41S10A6L5StarR255J229T6Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse3)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (19, true, 10), (20, true, 5), (21, true, 10), (22, true, 5), (23, true, 5), (25, true, 5), (26, true, 5), (27, true, 6), (28, true, 6), (29, true, 3), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 10), (34, true, 6), (35, true, 6), (36, true, 3), (37, true, 1), (38, true, 11), (41, true, 10), (46, true, 10), (48, true, 10), (49, true, 5), (50, true, 5), (51, true, 10), (53, true, 5), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (65, true, 10), (66, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse3)
    (cert := [(0, true, 70), (1, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (11, true, 35), (12, true, 35), (13, true, 35), (14, true, 60), (15, true, 70), (16, true, 70), (17, true, 70), (18, true, 70), (20, true, 35), (22, true, 35), (23, true, 35), (24, true, 50), (26, true, 10), (27, true, 42), (28, true, 42), (29, true, 21), (30, true, 35), (31, true, 35), (32, true, 35), (33, true, 70), (34, true, 42), (35, true, 42), (36, true, 21), (37, true, 7), (38, true, 77), (39, true, 10), (40, true, 20), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 60), (47, true, 60), (50, true, 60), (52, true, 60), (53, true, 25), (54, true, 10), (55, true, 70), (56, true, 70), (57, true, 70), (58, true, 70), (59, true, 70), (60, true, 70), (64, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
