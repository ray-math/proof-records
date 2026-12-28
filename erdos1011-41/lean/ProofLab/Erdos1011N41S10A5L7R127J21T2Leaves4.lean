import ProofLab.Erdos1011N41S10A5L7R127J21T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse4)
    (cert := [(18, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (61, false, 1), (64, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse4)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 1), (10, true, 1), (11, true, 8), (12, true, 1), (13, true, 1), (14, true, 32), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 28), (19, true, 1), (20, true, 4), (21, true, 4), (22, true, 32), (26, true, 1), (27, true, 8), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 4), (33, true, 4), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 4), (38, true, 3), (39, true, 8), (40, true, 2), (41, true, 3), (42, true, 1), (43, true, 3), (44, true, 8), (45, true, 4), (46, true, 4), (47, true, 2), (48, true, 3), (49, true, 4), (50, true, 2), (51, true, 4), (52, true, 3), (53, true, 1), (54, true, 3), (55, true, 4), (57, true, 32), (59, true, 4), (60, true, 4), (61, false, 28), (62, true, 4), (63, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
