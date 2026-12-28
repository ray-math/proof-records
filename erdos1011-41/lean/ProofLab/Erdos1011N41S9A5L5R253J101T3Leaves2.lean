import ProofLab.Erdos1011N41S9A5L5R253J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse2)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 2), (4, true, 12), (5, true, 4), (7, true, 10), (8, true, 12), (9, true, 4), (11, true, 2), (13, true, 8), (14, true, 10), (15, true, 2), (16, true, 2), (17, true, 6), (19, true, 12), (21, true, 4), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 100), (26, true, 2), (27, true, 10), (28, true, 4), (29, true, 10), (30, true, 2), (31, true, 10), (32, true, 4), (33, true, 10), (36, true, 22), (38, true, 12), (40, true, 22), (42, true, 10), (43, true, 12), (44, true, 12), (45, true, 10), (47, true, 22), (49, true, 44), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 10), (57, true, 4), (58, true, 10), (60, true, 4), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 9), (69, true, 12), (70, true, 12), (71, true, 12), (74, true, 12), (76, true, 2), (77, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse2)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 2), (8, true, 1), (10, true, 1), (12, true, 1), (14, true, 6), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (27, true, 4), (29, true, 4), (31, true, 2), (32, true, 4), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 42), (41, true, 8), (43, true, 8), (44, true, 2), (45, true, 2), (46, true, 4), (48, true, 8), (50, true, 16), (56, true, 4), (58, true, 4), (59, true, 2), (60, true, 2), (68, true, 4), (78, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
