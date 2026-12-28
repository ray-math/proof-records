import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse0)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 1), (3, true, 3), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 24), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 1), (19, true, 1), (20, true, 2), (21, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 2), (27, true, 22), (29, true, 4), (31, true, 1), (34, true, 1), (36, true, 2), (37, true, 1), (38, true, 2), (39, true, 1), (41, true, 1), (42, true, 4), (44, true, 4), (47, true, 4), (49, true, 4), (50, true, 2), (51, true, 2), (52, true, 4), (54, true, 8), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 24), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (69, false, 2), (70, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse0)
    (cert := [(1, true, 2), (3, true, 7), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 14), (18, true, 2), (19, true, 2), (20, true, 4), (22, true, 2), (24, true, 2), (25, true, 2), (26, true, 6), (28, true, 22), (30, true, 4), (32, true, 2), (33, true, 20), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (42, true, 6), (43, true, 2), (45, true, 2), (46, true, 4), (48, true, 4), (50, true, 2), (51, true, 2), (52, true, 4), (53, true, 8), (55, true, 2), (58, true, 6), (59, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (68, false, 20), (69, false, 6), (70, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
