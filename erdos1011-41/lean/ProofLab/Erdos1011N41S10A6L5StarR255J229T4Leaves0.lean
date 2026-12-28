import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse0)
    (cert := [(0, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 70), (15, true, 55), (16, true, 55), (17, true, 20), (19, true, 55), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 10), (26, true, 430), (28, true, 55), (30, true, 55), (31, true, 20), (32, true, 255), (33, true, 20), (34, true, 90), (36, true, 2), (38, true, 143), (39, true, 66), (40, true, 66), (41, true, 13), (42, true, 101), (43, true, 121), (44, true, 44), (45, true, 46), (47, true, 35), (48, true, 180), (49, true, 110), (50, true, 90), (52, true, 90), (54, true, 90), (57, true, 90), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 10), (62, true, 20), (63, true, 10), (64, true, 35), (65, true, 20), (66, true, 20), (67, true, 20), (69, true, 20), (70, true, 20), (71, true, 20), (73, false, 310), (76, false, 430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse0)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (22, true, 10), (27, true, 10), (28, true, 10), (29, true, 40), (30, true, 10), (31, true, 10), (32, true, 40), (33, true, 10), (35, true, 10), (36, true, 12), (37, true, 2), (38, true, 6), (39, true, 2), (40, true, 12), (41, true, 6), (42, true, 12), (43, true, 22), (46, true, 10), (48, true, 20), (49, true, 20), (51, true, 10), (53, true, 10), (55, true, 10), (56, true, 10), (58, true, 10), (63, true, 5), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, false, 50), (76, true, 10), (77, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse0_subset r hr


end ProofLab.Erdos1011N41
