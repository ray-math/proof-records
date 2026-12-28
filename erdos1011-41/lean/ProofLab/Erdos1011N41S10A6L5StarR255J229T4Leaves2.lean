import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse2)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (14, true, 5), (16, true, 5), (17, true, 5), (18, true, 45), (20, true, 5), (21, true, 5), (23, true, 20), (25, true, 5), (26, true, 5), (27, true, 10), (30, true, 6), (31, true, 6), (32, true, 3), (33, true, 6), (34, true, 6), (35, true, 3), (36, true, 6), (37, true, 11), (38, true, 5), (39, true, 15), (40, true, 10), (42, true, 10), (43, true, 10), (45, true, 10), (47, true, 10), (50, true, 5), (51, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, false, 25), (62, true, 10), (63, false, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse2)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (10, true, 15), (11, true, 20), (12, true, 20), (13, true, 10), (14, true, 20), (15, true, 10), (17, true, 30), (19, true, 30), (20, true, 20), (21, true, 20), (22, true, 10), (23, true, 70), (24, true, 10), (25, true, 30), (26, true, 30), (28, true, 15), (29, true, 15), (30, true, 22), (31, true, 22), (32, true, 6), (33, true, 22), (34, true, 22), (35, true, 6), (36, true, 12), (37, true, 22), (38, true, 30), (39, true, 50), (40, true, 40), (41, true, 30), (44, true, 30), (46, true, 30), (48, true, 15), (49, true, 15), (51, true, 30), (52, true, 5), (53, true, 10), (54, true, 30), (55, true, 30), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 30), (60, true, 30), (61, false, 90), (62, true, 60), (63, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse2_subset r hr


end ProofLab.Erdos1011N41
