import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (8, true, 1), (10, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 3), (18, true, 1), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 2), (27, true, 23), (30, true, 4), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (38, true, 4), (39, true, 2), (40, true, 2), (43, true, 1), (44, true, 1), (45, true, 3), (46, true, 1), (47, true, 4), (48, true, 4), (49, true, 1), (50, true, 2), (51, true, 1), (53, true, 8), (58, true, 2), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 1), (66, false, 2), (68, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse0)
    (cert := [(3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 10), (17, true, 10), (18, true, 10), (19, true, 40), (20, true, 10), (21, true, 10), (28, true, 10), (29, true, 30), (31, true, 12), (32, true, 12), (33, true, 26), (34, true, 25), (35, true, 25), (36, true, 1), (37, true, 1), (39, true, 25), (40, true, 25), (41, true, 1), (42, true, 1), (43, true, 14), (44, true, 14), (45, true, 10), (46, true, 40), (52, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (59, true, 25), (63, true, 10), (68, true, 10), (69, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
