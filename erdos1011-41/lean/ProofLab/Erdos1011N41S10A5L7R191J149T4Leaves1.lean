import ProofLab.Erdos1011N41S10A5L7R191J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t4_sparse1)
    (cert := [(11, true, 1), (20, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (59, true, 1), (62, false, 1), (63, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t4_sparse1)
    (cert := [(0, true, 18), (1, true, 180), (2, true, 18), (3, true, 180), (4, true, 18), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 180), (13, true, 198), (14, true, 132), (15, true, 66), (16, true, 22), (17, true, 22), (18, true, 154), (19, true, 90), (21, true, 198), (22, true, 198), (23, true, 90), (28, true, 154), (29, true, 44), (30, true, 198), (31, true, 18), (32, true, 18), (33, true, 54), (34, true, 90), (35, true, 198), (36, true, 198), (37, true, 90), (38, true, 180), (39, true, 18), (40, true, 220), (41, true, 88), (42, true, 66), (43, true, 22), (44, true, 220), (45, true, 176), (46, true, 22), (47, true, 220), (48, true, 90), (49, true, 90), (50, true, 90), (51, true, 72), (52, true, 18), (53, true, 36), (54, true, 54), (55, true, 90), (56, true, 45), (57, true, 54), (58, true, 198), (60, true, 198), (62, true, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
