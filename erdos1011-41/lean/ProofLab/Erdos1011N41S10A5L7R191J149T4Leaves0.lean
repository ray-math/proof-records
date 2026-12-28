import ProofLab.Erdos1011N41S10A5L7R191J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t4_sparse0)
    (cert := [(0, true, 108), (1, true, 108), (2, true, 18), (3, true, 90), (4, true, 108), (5, true, 108), (6, true, 108), (7, true, 108), (8, true, 108), (9, true, 108), (11, true, 108), (12, true, 18), (13, true, 16), (15, true, 110), (16, true, 16), (17, true, 110), (18, true, 108), (19, true, 18), (20, true, 486), (22, true, 126), (23, true, 126), (24, true, 126), (27, true, 18), (28, true, 108), (29, true, 126), (30, true, 32), (31, true, 94), (32, true, 126), (34, true, 108), (35, true, 18), (36, true, 142), (37, true, 110), (38, true, 48), (39, true, 32), (40, true, 142), (41, true, 30), (42, true, 34), (43, true, 142), (44, true, 16), (45, true, 2), (46, true, 18), (48, true, 108), (49, true, 126), (52, true, 126), (54, true, 90), (56, true, 36), (57, true, 90), (58, true, 36), (59, true, 108), (60, true, 18), (61, true, 63), (63, true, 90), (64, true, 108), (65, true, 108), (68, false, 126), (69, false, 486)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t4_sparse0)
    (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (8, true, 90), (9, true, 90), (10, true, 90), (11, true, 90), (13, true, 10), (14, true, 10), (15, true, 70), (16, true, 10), (17, true, 80), (18, true, 54), (21, true, 90), (22, true, 90), (23, true, 90), (25, true, 18), (26, true, 36), (28, true, 54), (29, true, 90), (30, true, 20), (31, true, 70), (33, true, 54), (34, true, 90), (36, true, 100), (37, true, 80), (38, true, 30), (39, true, 30), (40, true, 100), (41, true, 20), (42, true, 10), (43, true, 100), (46, true, 36), (47, true, 18), (50, true, 54), (51, true, 36), (53, true, 18), (54, true, 18), (55, true, 18), (56, true, 18), (58, true, 54), (59, true, 54), (61, true, 9), (62, true, 36), (64, true, 90), (65, true, 90), (68, false, 54), (69, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
