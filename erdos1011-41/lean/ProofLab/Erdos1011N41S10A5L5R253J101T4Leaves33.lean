import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(1142, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1126, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(1142, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1126, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse33)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 3), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (16, true, 1), (23, true, 1), (24, true, 2), (25, true, 1), (26, true, 5), (27, true, 3), (28, true, 2), (29, true, 1), (30, true, 5), (31, true, 4), (32, true, 4), (33, true, 5), (34, true, 5), (35, true, 1), (36, true, 1), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 1), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 4), (52, true, 2), (53, true, 5), (54, true, 5), (55, true, 4), (56, true, 2), (65, true, 2), (73, true, 5), (74, true, 5), (75, true, 3), (76, true, 8), (78, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse33_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse33)
    (cert := [(17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (55, true, 1), (68, false, 1), (69, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse33_subset r hr


end ProofLab.Erdos1011N41
