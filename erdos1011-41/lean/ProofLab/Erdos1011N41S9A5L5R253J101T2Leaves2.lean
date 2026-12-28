import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse2)
    (cert := [(0, true, 10), (1, true, 5), (7, true, 10), (9, true, 5), (10, true, 10), (11, true, 10), (15, true, 5), (16, true, 5), (17, true, 10), (18, true, 5), (23, true, 5), (24, true, 10), (25, true, 10), (26, true, 5), (27, true, 6), (28, true, 3), (29, true, 6), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 10), (36, true, 45), (37, true, 10), (38, true, 10), (39, true, 5), (40, true, 5), (41, true, 10), (44, true, 20), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 6), (51, true, 3), (52, true, 6), (54, true, 1), (55, true, 11), (57, true, 10), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (65, true, 5), (67, true, 10), (68, true, 10), (70, true, 5), (71, true, 10), (72, true, 5), (73, true, 10), (74, true, 10), (76, false, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse2)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 4), (15, true, 4), (16, true, 4), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 2), (22, true, 4), (24, true, 2), (26, true, 4), (28, true, 2), (29, true, 8), (30, true, 20), (34, true, 10), (42, true, 2), (43, true, 2), (44, true, 2), (49, true, 4), (52, true, 10), (53, true, 12), (55, true, 8), (56, true, 2), (58, true, 8), (64, true, 1), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 2), (73, true, 2), (77, false, 14), (78, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
