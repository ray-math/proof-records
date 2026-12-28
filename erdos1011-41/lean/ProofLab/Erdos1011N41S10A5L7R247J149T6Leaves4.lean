import ProofLab.Erdos1011N41S10A5L7R247J149T6Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse4)
    (cert := [(7, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (56, true, 1), (59, false, 1), (63, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse4)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 60), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 24), (14, true, 24), (15, true, 12), (16, true, 24), (22, true, 348), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 84), (27, true, 1), (28, true, 22), (29, true, 23), (30, true, 24), (31, true, 16), (32, true, 84), (33, true, 1), (34, true, 24), (35, true, 7), (36, true, 23), (37, true, 24), (38, true, 7), (39, true, 1), (40, true, 24), (41, true, 16), (42, true, 23), (43, true, 22), (44, true, 84), (45, true, 24), (46, true, 36), (47, true, 24), (48, true, 84), (49, true, 24), (50, true, 12), (51, true, 24), (52, true, 24), (53, true, 1), (54, true, 41), (55, true, 24), (56, true, 24), (57, true, 24), (64, false, 348)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
