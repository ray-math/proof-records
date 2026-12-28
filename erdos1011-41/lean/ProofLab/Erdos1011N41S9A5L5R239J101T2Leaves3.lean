import ProofLab.Erdos1011N41S9A5L5R239J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse3)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 9), (3, true, 9), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 9), (11, true, 9), (12, true, 4), (13, true, 4), (14, true, 9), (15, true, 9), (16, true, 9), (17, true, 9), (18, true, 9), (19, true, 9), (20, true, 4), (25, true, 4), (26, true, 18), (27, true, 9), (28, true, 18), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 14), (33, true, 6), (34, true, 2), (35, true, 4), (36, true, 6), (37, true, 16), (38, true, 9), (39, true, 9), (40, true, 9), (41, true, 9), (42, true, 18), (43, true, 4), (44, true, 5), (45, true, 9), (46, true, 9), (47, true, 5), (50, false, 4), (51, true, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse3)
    (cert := [(21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (49, false, 1), (50, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
