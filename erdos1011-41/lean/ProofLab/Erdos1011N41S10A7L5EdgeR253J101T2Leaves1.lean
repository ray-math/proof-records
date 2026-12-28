import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse1)
    (cert := [(0, true, 10), (1, true, 16), (2, true, 16), (3, true, 8), (4, true, 6), (5, true, 11), (6, true, 5), (7, true, 5), (8, true, 16), (9, true, 16), (10, true, 11), (11, true, 8), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 144), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 10), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 16), (24, true, 8), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 128), (30, true, 24), (32, true, 6), (34, true, 6), (35, true, 4), (36, true, 10), (37, true, 16), (38, true, 6), (39, true, 10), (40, true, 4), (41, true, 16), (43, true, 24), (45, true, 24), (47, true, 24), (48, true, 16), (49, true, 8), (50, true, 8), (51, true, 16), (53, true, 48), (54, true, 6), (55, true, 4), (56, true, 16), (57, true, 10), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 144), (62, true, 16), (63, true, 16), (64, true, 8), (65, true, 16), (69, false, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse1)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 2), (5, true, 3), (6, true, 1), (7, true, 1), (8, true, 4), (9, true, 4), (10, true, 3), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 2), (20, true, 22), (21, true, 2), (22, true, 2), (23, true, 4), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 24), (31, true, 4), (32, true, 2), (33, true, 20), (34, true, 2), (36, true, 2), (37, true, 4), (38, true, 2), (39, true, 2), (41, true, 4), (42, true, 4), (44, true, 4), (46, true, 4), (48, true, 4), (50, true, 4), (52, true, 8), (54, true, 2), (56, true, 4), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 4), (62, true, 4), (63, true, 4), (65, true, 4), (67, false, 20), (69, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
