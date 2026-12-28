import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse3)
    (cert := [(0, true, 30), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 6), (5, true, 84), (6, true, 84), (7, true, 6), (8, true, 84), (9, true, 84), (10, true, 26), (11, true, 26), (12, true, 42), (13, true, 6), (14, true, 36), (15, true, 42), (16, true, 26), (17, true, 26), (18, true, 26), (19, true, 26), (20, true, 84), (21, true, 42), (22, true, 84), (23, true, 84), (24, true, 84), (25, true, 84), (26, true, 84), (27, true, 84), (29, true, 20), (30, true, 6), (31, true, 6), (32, true, 36), (33, true, 36), (34, true, 6), (35, true, 42), (36, true, 26), (37, true, 2), (38, true, 24), (39, true, 26), (40, true, 26), (41, true, 42), (42, true, 42), (43, true, 42), (44, true, 20), (45, true, 6), (46, true, 12), (47, true, 14), (48, true, 26), (49, true, 26), (50, true, 42), (51, true, 84), (52, true, 26), (53, true, 42), (54, true, 84), (55, true, 42), (56, true, 42), (57, true, 42), (61, true, 26), (62, true, 26), (63, true, 26), (64, true, 26), (65, true, 26), (66, true, 13), (67, true, 29), (68, true, 84), (69, true, 84), (70, true, 84), (71, true, 84), (73, true, 84), (77, true, 546)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse3)
    (cert := [(28, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (72, false, 1), (76, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
