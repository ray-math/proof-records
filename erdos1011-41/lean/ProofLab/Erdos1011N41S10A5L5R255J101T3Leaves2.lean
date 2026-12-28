import ProofLab.Erdos1011N41S10A5L5R255J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse2)
    (cert := [(2, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 32), (14, true, 9), (15, true, 9), (16, true, 9), (17, true, 48), (19, true, 9), (20, true, 144), (21, true, 9), (22, true, 16), (23, true, 9), (24, true, 47), (25, true, 16), (26, true, 16), (27, true, 48), (30, true, 9), (31, true, 176), (35, true, 7), (36, true, 50), (39, true, 57), (41, true, 7), (42, true, 5), (43, true, 6), (44, true, 7), (45, true, 50), (46, true, 16), (47, true, 2), (48, true, 48), (50, true, 48), (52, true, 48), (55, true, 16), (56, true, 16), (57, true, 16), (59, true, 57), (60, true, 7), (62, true, 11), (64, true, 7), (65, true, 11), (66, true, 2), (67, true, 7), (69, true, 7), (70, true, 11), (72, true, 9), (73, true, 9), (74, true, 15), (75, true, 16), (76, true, 16), (78, true, 16), (79, true, 144), (80, true, 16), (81, true, 16), (82, true, 16), (83, false, 56), (84, false, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse2)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 10), (19, true, 2), (21, true, 2), (22, true, 35), (23, true, 2), (24, true, 4), (25, true, 5), (28, true, 5), (29, true, 5), (30, true, 2), (32, true, 5), (33, true, 5), (34, true, 8), (35, true, 3), (36, true, 9), (37, true, 35), (38, true, 3), (39, true, 9), (40, true, 3), (41, true, 1), (44, true, 3), (45, true, 9), (46, true, 4), (49, true, 10), (51, true, 10), (53, true, 5), (54, true, 5), (55, true, 10), (58, true, 3), (59, true, 9), (61, true, 1), (62, true, 3), (63, true, 2), (64, true, 2), (68, true, 2), (69, true, 4), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 3), (76, true, 5), (77, true, 5), (78, true, 5), (80, true, 35), (81, true, 5), (83, false, 6), (84, true, 18), (85, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
