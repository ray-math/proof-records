import ProofLab.Erdos1011N41S8L7R247J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R247J149t4_sparse0)
    (cert := [(0, true, 30), (3, true, 30), (5, true, 28), (6, true, 6), (7, true, 4), (8, true, 28), (9, true, 34), (10, true, 4), (11, true, 2), (12, true, 6), (13, true, 68), (14, true, 52), (15, true, 6), (16, true, 2), (17, true, 6), (18, true, 6), (19, true, 6), (22, true, 4), (23, true, 2), (24, true, 6), (25, true, 24), (26, true, 2), (27, true, 24), (28, true, 24), (29, true, 2), (30, true, 2), (31, true, 24), (32, true, 2), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 3), (38, true, 6), (39, true, 12), (40, true, 12), (41, true, 30), (42, true, 4), (43, true, 2), (44, true, 6), (45, true, 24), (46, false, 52), (47, false, 68), (48, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R247J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R247J149t4_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (37, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (48, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
