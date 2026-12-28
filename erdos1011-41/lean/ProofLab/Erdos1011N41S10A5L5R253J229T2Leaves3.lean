import ProofLab.Erdos1011N41S10A5L5R253J229T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse3)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (7, true, 16), (8, true, 6), (9, true, 24), (10, true, 30), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 30), (18, true, 14), (19, true, 2), (20, true, 6), (21, true, 10), (22, true, 14), (23, true, 2), (24, true, 130), (25, true, 18), (26, true, 12), (28, true, 30), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 16), (34, true, 2), (35, true, 14), (36, true, 2), (37, true, 14), (38, true, 30), (39, true, 6), (40, true, 18), (42, true, 12), (43, true, 36), (45, true, 30), (46, true, 24), (47, true, 30), (49, true, 6), (50, true, 16), (51, true, 16), (52, true, 16), (53, true, 6), (54, true, 10), (55, true, 14), (56, true, 2), (57, true, 16), (58, true, 16), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 1), (66, true, 14), (68, true, 30), (69, true, 30), (70, true, 30), (71, true, 14), (72, true, 30), (73, true, 30), (74, true, 30), (75, true, 30), (76, true, 30), (77, false, 130), (78, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse3)
    (cert := [(6, true, 10), (8, true, 2), (9, true, 8), (10, true, 10), (26, true, 10), (27, true, 40), (29, true, 10), (38, true, 10), (39, true, 12), (40, true, 12), (41, true, 2), (42, true, 4), (43, true, 12), (44, true, 2), (45, true, 10), (48, true, 20), (67, true, 5), (78, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
