import ProofLab.Erdos1011N41S10A6L5StarR253J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse1)
    (cert := [(0, true, 15), (1, true, 21), (2, true, 21), (3, true, 21), (5, true, 21), (6, true, 21), (7, true, 21), (8, true, 21), (9, true, 12), (10, true, 9), (11, true, 21), (12, true, 42), (14, true, 21), (15, true, 21), (17, true, 6), (19, true, 42), (20, true, 7), (21, true, 7), (22, true, 28), (23, true, 168), (24, true, 42), (26, true, 21), (27, true, 21), (30, true, 6), (32, true, 42), (35, true, 42), (36, true, 7), (37, true, 49), (38, true, 21), (39, true, 7), (40, true, 42), (41, true, 84), (42, true, 6), (46, true, 6), (49, true, 6), (50, true, 6), (52, true, 6), (53, true, 21), (54, true, 3), (55, true, 21), (56, true, 3), (58, true, 42), (59, true, 35), (61, true, 49), (63, true, 28), (64, true, 14), (65, true, 49), (66, true, 7), (67, true, 21), (68, true, 21), (70, true, 6), (71, true, 15), (72, true, 6), (73, true, 21), (74, true, 21), (76, true, 21), (78, false, 168), (81, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse1)
    (cert := [(1, true, 126), (2, true, 126), (3, true, 54), (4, true, 126), (5, true, 126), (7, true, 126), (9, true, 18), (10, true, 108), (11, true, 126), (12, true, 112), (13, true, 14), (15, true, 126), (16, true, 72), (18, true, 126), (20, true, 28), (21, true, 70), (22, true, 28), (23, true, 378), (24, true, 126), (25, true, 126), (28, true, 126), (29, true, 72), (31, true, 14), (32, true, 70), (33, true, 42), (34, true, 126), (36, true, 140), (38, true, 112), (40, true, 126), (41, true, 252), (43, true, 72), (44, true, 54), (45, true, 18), (47, true, 36), (48, true, 36), (51, true, 72), (52, true, 72), (54, true, 126), (55, true, 54), (57, true, 18), (58, true, 126), (60, true, 14), (61, true, 98), (62, true, 140), (63, true, 14), (65, true, 140), (67, true, 126), (69, true, 9), (70, true, 54), (72, true, 126), (73, true, 126), (74, true, 126), (75, true, 72), (76, true, 126), (78, false, 378), (79, true, 126), (80, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
