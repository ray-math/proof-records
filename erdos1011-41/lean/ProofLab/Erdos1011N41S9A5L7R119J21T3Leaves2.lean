import ProofLab.Erdos1011N41S9A5L7R119J21T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t3_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 8), (16, true, 2), (23, true, 4), (27, true, 4), (28, true, 8), (33, true, 2), (40, true, 2), (41, true, 2), (42, true, 4), (43, true, 4), (46, true, 4), (47, true, 2), (50, true, 2), (51, true, 4), (52, true, 2), (53, true, 6), (56, true, 2), (60, true, 4), (62, true, 4), (63, true, 4), (66, true, 4), (67, true, 4), (68, true, 4), (71, true, 1), (72, true, 5), (73, true, 4), (76, false, 4), (77, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t3_sparse2)
    (cert := [(0, true, 478), (3, true, 478), (4, true, 116), (6, true, 82), (7, true, 280), (8, true, 478), (10, true, 478), (11, true, 412), (12, true, 868), (13, true, 66), (14, true, 66), (15, true, 66), (17, true, 130), (18, true, 66), (19, true, 66), (20, true, 66), (21, true, 18), (22, true, 48), (24, true, 412), (25, true, 412), (26, true, 478), (29, true, 66), (30, true, 66), (31, true, 66), (32, true, 130), (34, true, 66), (35, true, 66), (36, true, 34), (37, true, 32), (38, true, 66), (39, true, 66), (40, true, 130), (41, true, 196), (42, true, 412), (43, true, 412), (44, true, 412), (45, true, 44), (47, true, 130), (48, true, 66), (49, true, 130), (51, true, 412), (52, true, 152), (54, true, 152), (55, true, 282), (56, true, 412), (57, true, 66), (58, true, 66), (59, true, 66), (61, true, 368), (62, true, 412), (63, true, 412), (64, true, 88), (65, true, 66), (66, true, 412), (68, true, 478), (69, true, 390), (70, true, 66), (71, true, 65), (72, true, 575), (73, true, 478), (74, true, 412), (75, true, 66), (76, true, 1302)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
