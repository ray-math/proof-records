import ProofLab.Erdos1011N41S10A5L5R255J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse4)
    (cert := [(0, true, 100), (1, true, 160), (2, true, 125), (3, true, 160), (4, true, 35), (5, true, 160), (6, true, 160), (7, true, 35), (8, true, 160), (9, true, 125), (10, true, 160), (11, true, 160), (12, true, 35), (13, true, 160), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 64), (18, true, 32), (19, true, 30), (20, true, 30), (21, true, 160), (22, true, 30), (23, true, 100), (24, true, 160), (25, true, 64), (26, true, 96), (27, true, 30), (28, true, 160), (29, true, 160), (30, true, 160), (31, true, 130), (32, true, 60), (33, true, 60), (34, true, 130), (35, true, 10), (36, true, 50), (37, true, 130), (38, true, 60), (39, true, 60), (40, true, 96), (41, true, 96), (42, true, 96), (43, true, 64), (44, true, 32), (45, true, 70), (46, true, 120), (47, true, 60), (48, true, 60), (49, true, 20), (50, true, 10), (51, true, 60), (52, true, 30), (53, true, 23), (54, true, 7), (55, true, 50), (56, true, 160), (57, true, 160), (58, true, 25), (60, true, 160), (61, true, 160), (62, true, 64), (63, true, 70), (64, true, 480)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
