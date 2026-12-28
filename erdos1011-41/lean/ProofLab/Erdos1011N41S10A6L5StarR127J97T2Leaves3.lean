import ProofLab.Erdos1011N41S10A6L5StarR127J97T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse3)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 35), (5, true, 7), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 84), (10, true, 14), (11, true, 84), (12, true, 84), (13, true, 49), (14, true, 49), (15, true, 14), (16, true, 35), (17, true, 42), (18, true, 7), (19, true, 18), (20, true, 16), (21, true, 84), (26, true, 84), (27, true, 84), (28, true, 168), (29, true, 49), (30, true, 49), (31, true, 49), (32, true, 42), (33, true, 7), (34, true, 32), (35, true, 2), (36, true, 49), (37, true, 49), (38, true, 49), (39, true, 14), (40, true, 35), (41, true, 34), (42, true, 84), (43, true, 28), (44, true, 35), (45, true, 84), (46, true, 63), (47, true, 21), (48, true, 84), (49, true, 42), (50, true, 70), (51, true, 77), (52, true, 34), (53, true, 34), (54, true, 34), (55, true, 84), (56, true, 48), (57, true, 17), (58, true, 32), (59, true, 84), (60, true, 84), (61, true, 84), (62, false, 84), (66, true, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse3)
    (cert := [(22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (64, false, 1), (65, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
