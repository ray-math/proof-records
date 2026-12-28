import ProofLab.Erdos1011N41S10A5L5R125J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse1)
    (cert := [(0, true, 130), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 20), (14, true, 2), (16, true, 2), (17, true, 10), (18, true, 10), (19, true, 10), (22, true, 2), (23, true, 140), (24, true, 130), (25, true, 10), (29, true, 2), (32, true, 2), (33, true, 30), (35, true, 2), (36, true, 2), (39, true, 2), (40, true, 30), (41, true, 2), (42, true, 30), (43, true, 2), (44, true, 8), (46, true, 8), (47, true, 6), (49, true, 10), (50, true, 2), (51, true, 10), (53, true, 6), (54, true, 10), (55, true, 6), (56, true, 30), (57, true, 10), (58, true, 10), (59, true, 2), (61, true, 8), (63, true, 10), (64, true, 8), (65, true, 10), (66, true, 2), (68, true, 2), (70, true, 10), (71, true, 10), (72, true, 8), (74, true, 4), (76, true, 1), (77, true, 14), (78, true, 10), (79, true, 10), (80, true, 10), (81, false, 130), (82, true, 10), (84, true, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse1)
    (cert := [(0, true, 70), (1, true, 6), (2, true, 6), (4, true, 6), (6, true, 6), (8, true, 6), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 10), (14, true, 2), (15, true, 2), (17, true, 6), (18, true, 6), (20, true, 4), (21, true, 2), (24, true, 64), (25, true, 6), (26, true, 6), (27, true, 70), (28, true, 6), (30, true, 2), (31, true, 2), (33, true, 16), (34, true, 2), (37, true, 2), (38, true, 2), (40, true, 16), (41, true, 2), (42, true, 16), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (50, true, 2), (52, true, 2), (53, true, 4), (54, true, 6), (55, true, 6), (56, true, 16), (57, true, 6), (58, true, 2), (59, true, 2), (60, true, 6), (62, true, 6), (63, true, 6), (64, true, 4), (67, true, 2), (69, true, 4), (71, true, 4), (73, true, 6), (75, true, 4), (76, true, 1), (77, true, 7), (78, true, 6), (79, true, 6), (81, false, 64), (82, true, 6), (83, true, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
