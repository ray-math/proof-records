import ProofLab.Erdos1011N41S10A5L7R63J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R63J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 63 21 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 63 21 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R63J21t2_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (3, true, 7), (6, true, 7), (8, true, 7), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 1), (16, true, 7), (17, true, 5), (18, true, 4), (19, true, 7), (20, true, 1), (21, true, 6), (23, true, 6), (25, true, 7), (26, true, 5), (27, true, 98), (30, true, 12), (32, true, 6), (33, true, 1), (34, true, 5), (37, true, 12), (40, true, 12), (41, true, 6), (44, true, 6), (47, true, 12), (48, true, 1), (49, true, 5), (51, true, 3), (52, true, 7), (53, true, 2), (54, true, 2), (55, true, 4), (58, true, 12), (60, true, 12), (62, true, 6), (64, true, 1), (65, true, 1), (67, true, 7), (68, true, 1), (69, true, 3), (70, true, 2), (71, true, 3), (72, true, 7), (74, true, 5), (75, true, 7), (76, true, 4), (77, true, 7), (79, true, 12), (82, true, 6), (83, true, 7), (84, false, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R63J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R63J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 63 21 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 63 21 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R63J21t2_sparse0)
    (cert := [(0, true, 52), (2, true, 80), (3, true, 52), (4, true, 80), (5, true, 52), (6, true, 132), (7, true, 132), (9, true, 132), (10, true, 132), (11, true, 132), (13, true, 132), (14, true, 58), (15, true, 132), (17, true, 22), (19, true, 74), (21, true, 110), (22, true, 44), (23, true, 132), (24, true, 22), (25, true, 74), (28, true, 132), (29, true, 74), (31, true, 22), (32, true, 132), (34, true, 44), (35, true, 110), (36, true, 74), (38, true, 48), (39, true, 26), (41, true, 132), (42, true, 22), (43, true, 22), (44, true, 132), (45, true, 16), (46, true, 58), (49, true, 132), (50, true, 22), (51, true, 64), (52, true, 10), (54, true, 88), (55, true, 66), (56, true, 16), (57, true, 58), (59, true, 74), (61, true, 22), (63, true, 132), (66, true, 132), (67, true, 66), (69, true, 88), (71, true, 22), (72, true, 58), (73, true, 16), (75, true, 132), (76, true, 44), (77, true, 132), (78, true, 74), (80, true, 37), (81, true, 40), (83, true, 132), (84, true, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R63J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
