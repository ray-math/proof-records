import ProofLab.Erdos1011N41S10A5L5R125J101T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t3_sparse9)
    (cert := [(0, true, 170), (1, true, 140), (2, true, 170), (3, true, 160), (4, true, 170), (5, true, 170), (6, true, 30), (7, true, 130), (8, true, 10), (9, true, 170), (10, true, 140), (11, true, 170), (12, true, 170), (13, true, 30), (14, true, 10), (15, true, 40), (16, true, 40), (17, true, 30), (18, true, 41), (19, true, 71), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 170), (26, true, 170), (27, true, 170), (28, true, 170), (29, true, 40), (30, true, 71), (31, true, 71), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 40), (36, true, 20), (37, true, 20), (38, true, 71), (39, true, 71), (40, true, 40), (41, true, 40), (42, true, 40), (43, true, 40), (44, true, 40), (45, true, 30), (46, true, 10), (47, true, 71), (48, true, 129), (49, true, 13), (50, true, 99), (51, true, 56), (52, true, 15), (53, true, 40), (54, true, 13), (55, true, 18), (56, true, 170), (57, true, 40), (58, true, 40), (59, true, 40), (60, true, 30), (61, true, 10), (62, true, 40), (63, true, 40), (64, true, 40), (65, true, 26), (66, true, 19), (67, true, 40), (68, true, 170), (69, true, 170), (70, true, 170), (71, true, 170), (72, true, 170), (73, true, 510), (74, true, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
