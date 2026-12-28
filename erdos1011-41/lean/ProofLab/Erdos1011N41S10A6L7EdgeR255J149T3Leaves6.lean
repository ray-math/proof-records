import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse6)
    (cert := [(2, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (18, true, 10), (19, true, 10), (20, true, 20), (21, true, 30), (22, true, 10), (23, true, 10), (24, true, 20), (25, true, 20), (26, true, 10), (27, true, 20), (28, true, 10), (29, true, 170), (32, true, 30), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 14), (38, true, 14), (39, true, 2), (40, true, 30), (42, true, 14), (43, true, 14), (44, true, 2), (45, true, 4), (46, true, 4), (47, true, 20), (48, true, 10), (49, true, 30), (52, true, 30), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 60), (59, true, 15), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (66, false, 20), (67, true, 40), (69, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse6)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (5, true, 6), (8, true, 6), (10, true, 6), (11, true, 6), (12, true, 2), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 4), (18, true, 6), (19, true, 6), (20, true, 8), (21, true, 14), (22, true, 6), (24, true, 14), (25, true, 8), (26, true, 6), (27, true, 4), (28, true, 6), (30, true, 4), (31, true, 78), (33, true, 14), (34, true, 6), (35, true, 6), (36, true, 2), (37, true, 6), (38, true, 6), (39, true, 2), (41, true, 14), (42, true, 6), (43, true, 6), (44, true, 2), (47, true, 8), (48, true, 6), (50, true, 14), (51, true, 6), (52, true, 2), (53, true, 6), (55, true, 14), (58, true, 28), (59, true, 7), (62, true, 14), (63, true, 4), (64, true, 6), (66, false, 8), (67, true, 16), (69, true, 4), (70, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
