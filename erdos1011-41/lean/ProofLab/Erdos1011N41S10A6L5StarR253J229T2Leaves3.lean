import ProofLab.Erdos1011N41S10A6L5StarR253J229T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t2_sparse3)
    (cert := [(0, true, 30), (1, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (12, true, 15), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 28), (17, true, 12), (18, true, 10), (19, true, 20), (20, true, 20), (22, true, 30), (23, true, 10), (24, true, 38), (25, true, 2), (26, true, 120), (29, true, 40), (31, true, 30), (32, true, 30), (33, true, 30), (34, true, 16), (35, true, 24), (36, true, 8), (37, true, 38), (38, true, 2), (39, true, 38), (40, true, 40), (41, true, 70), (42, true, 30), (45, true, 15), (46, true, 15), (48, true, 15), (49, true, 15), (51, true, 15), (52, true, 15), (53, true, 30), (55, true, 15), (56, true, 15), (57, true, 5), (58, true, 10), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 30), (63, true, 30), (64, true, 30), (65, true, 30), (67, true, 60), (69, false, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 10), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 1), (17, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (27, true, 4), (28, true, 2), (30, true, 8), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (41, true, 4), (43, true, 2), (44, true, 2), (47, true, 2), (50, true, 1), (51, true, 1), (53, true, 2), (54, true, 2), (58, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 4), (68, false, 8), (69, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
