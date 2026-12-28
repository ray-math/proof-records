import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse1)
    (cert := [(1, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (28, true, 10), (29, true, 40), (30, true, 10), (32, true, 5), (33, true, 5), (34, true, 12), (35, true, 2), (36, true, 6), (37, true, 2), (38, true, 12), (39, true, 6), (40, true, 12), (41, true, 22), (44, true, 10), (45, true, 20), (46, true, 20), (49, true, 10), (54, true, 10), (56, true, 10), (57, true, 5), (58, true, 5), (59, true, 10), (61, true, 5), (63, true, 10), (64, true, 10), (65, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, false, 50), (74, true, 10), (75, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse1)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (4, true, 70), (5, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (16, true, 70), (17, true, 70), (18, true, 60), (19, true, 70), (20, true, 70), (21, true, 70), (22, true, 70), (24, true, 70), (26, true, 70), (27, true, 70), (29, true, 280), (30, true, 70), (31, true, 50), (33, true, 10), (34, true, 84), (35, true, 56), (37, true, 84), (38, true, 56), (40, true, 84), (41, true, 14), (42, true, 28), (43, true, 28), (44, true, 154), (45, true, 140), (46, true, 140), (47, true, 10), (48, true, 20), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 60), (55, true, 60), (58, true, 60), (60, true, 60), (61, true, 25), (62, true, 10), (63, true, 70), (65, true, 70), (66, true, 70), (67, true, 70), (68, true, 70), (69, true, 70), (71, false, 350), (73, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse1_subset r hr


end ProofLab.Erdos1011N41
