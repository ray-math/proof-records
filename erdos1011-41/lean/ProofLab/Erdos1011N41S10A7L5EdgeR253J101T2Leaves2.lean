import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse2)
    (cert := [(0, true, 10), (1, true, 16), (4, true, 16), (6, true, 8), (7, true, 6), (8, true, 11), (9, true, 5), (10, true, 5), (11, true, 16), (12, true, 16), (13, true, 11), (14, true, 8), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 144), (19, true, 16), (20, true, 16), (21, true, 16), (22, true, 10), (23, true, 6), (24, true, 6), (26, true, 6), (27, true, 8), (28, true, 16), (30, true, 6), (32, true, 6), (33, true, 6), (36, true, 128), (38, true, 24), (40, true, 6), (42, true, 6), (44, true, 4), (46, true, 10), (47, true, 16), (48, true, 6), (50, true, 10), (51, true, 4), (52, true, 16), (53, true, 24), (54, true, 24), (55, true, 8), (56, true, 16), (57, true, 16), (58, true, 8), (59, true, 24), (62, true, 48), (63, true, 6), (64, true, 4), (65, true, 16), (66, true, 10), (74, true, 6), (76, true, 6), (77, true, 6), (78, true, 16), (79, true, 16), (80, true, 144), (81, true, 8), (82, true, 16), (86, false, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse2)
    (cert := [(2, true, 3), (3, true, 3), (5, true, 3), (6, true, 3), (8, true, 27), (11, true, 3), (12, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (24, true, 6), (25, true, 3), (26, true, 3), (29, true, 5), (30, true, 1), (31, true, 6), (34, true, 6), (35, true, 24), (37, true, 27), (39, true, 2), (40, true, 4), (41, true, 3), (42, true, 4), (43, true, 2), (45, true, 3), (46, true, 2), (47, true, 7), (49, true, 6), (52, true, 12), (60, true, 3), (61, true, 3), (63, true, 6), (65, true, 7), (66, true, 5), (67, true, 4), (68, true, 1), (69, true, 7), (70, true, 1), (71, true, 1), (72, true, 3), (73, true, 3), (75, true, 3), (78, true, 3), (79, true, 3), (84, true, 3), (85, false, 24), (86, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
