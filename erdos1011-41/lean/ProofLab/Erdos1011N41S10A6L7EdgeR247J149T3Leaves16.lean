import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse16)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 1), (22, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 10), (32, true, 1), (35, true, 1), (37, true, 1), (38, true, 2), (39, true, 1), (41, true, 1), (42, true, 2), (43, true, 2), (44, true, 1), (48, true, 2), (50, true, 1), (53, true, 1), (54, true, 2), (56, true, 1), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 4), (65, true, 1), (67, true, 2), (68, true, 2), (70, true, 4), (71, true, 2), (72, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse16)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (5, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (20, true, 10), (21, true, 4), (22, true, 6), (23, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 50), (31, true, 10), (32, true, 10), (33, true, 8), (34, true, 2), (36, true, 10), (40, true, 10), (41, true, 20), (45, true, 10), (46, true, 2), (47, true, 2), (49, true, 6), (50, true, 12), (51, true, 2), (52, true, 10), (53, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (62, true, 10), (64, true, 5), (66, true, 10), (69, true, 10), (70, true, 20), (71, true, 10), (72, true, 10), (80, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse16_subset r hr


end ProofLab.Erdos1011N41
