import ProofLab.Erdos1011N41S8L5R111J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse3)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 4), (8, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (22, true, 16), (25, true, 12), (38, true, 2), (39, true, 2), (40, true, 2), (50, true, 6), (52, true, 3), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (62, true, 2), (63, false, 16)])
    (bcert := [(118, false, 4), (230, false, 4), (236, false, 4), (238, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse3)
    (cert := [(0, true, 32), (4, true, 26), (8, true, 26), (9, true, 6), (10, true, 2), (11, true, 4), (12, true, 26), (13, true, 6), (14, true, 26), (15, true, 26), (16, true, 26), (17, true, 26), (18, true, 208), (19, true, 26), (20, true, 6), (21, true, 26), (23, true, 6), (24, true, 6), (25, true, 32), (26, true, 26), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 26), (31, true, 26), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 26), (36, true, 26), (37, true, 26), (38, true, 52), (41, true, 6), (42, true, 20), (43, true, 2), (44, true, 10), (45, true, 6), (46, true, 26), (47, true, 20), (48, true, 6), (49, true, 52), (51, true, 13), (53, true, 32), (54, true, 32), (55, true, 6), (56, true, 32), (57, true, 32), (58, true, 26), (59, true, 6), (61, true, 26), (62, true, 26), (64, false, 208)])
    (bcert := [(246, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
