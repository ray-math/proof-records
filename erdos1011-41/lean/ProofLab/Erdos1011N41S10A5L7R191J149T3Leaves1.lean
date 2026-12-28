import ProofLab.Erdos1011N41S10A5L7R191J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse1)
    (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (8, true, 90), (9, true, 90), (10, true, 90), (11, true, 10), (12, true, 80), (13, true, 90), (14, true, 36), (15, true, 90), (16, true, 90), (17, true, 90), (19, true, 90), (20, true, 90), (21, true, 36), (23, true, 36), (24, true, 90), (25, true, 80), (26, true, 10), (27, true, 36), (30, true, 90), (31, true, 20), (32, true, 10), (33, true, 100), (34, true, 50), (35, true, 10), (36, true, 20), (37, true, 100), (38, true, 50), (39, true, 10), (40, true, 100), (41, true, 36), (43, true, 18), (44, true, 18), (45, true, 36), (46, true, 18), (47, true, 18), (48, true, 36), (50, true, 36), (51, true, 18), (52, true, 27), (53, true, 90), (54, true, 90), (55, true, 90), (61, false, 36), (62, true, 90), (63, true, 90), (64, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse1)
    (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (10, true, 90), (11, true, 10), (12, true, 80), (13, true, 90), (14, true, 54), (15, true, 90), (16, true, 90), (18, true, 90), (19, true, 90), (20, true, 90), (21, true, 54), (22, true, 36), (23, true, 18), (24, true, 90), (25, true, 80), (26, true, 10), (27, true, 18), (28, true, 36), (29, true, 90), (31, true, 20), (32, true, 10), (33, true, 100), (34, true, 50), (35, true, 10), (36, true, 20), (37, true, 100), (38, true, 50), (39, true, 10), (40, true, 100), (42, true, 54), (43, true, 18), (44, true, 36), (45, true, 54), (46, true, 36), (47, true, 18), (48, true, 54), (49, true, 54), (51, true, 27), (52, true, 18), (53, true, 90), (54, true, 90), (55, true, 90), (61, false, 54), (62, true, 90), (63, true, 90), (64, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
