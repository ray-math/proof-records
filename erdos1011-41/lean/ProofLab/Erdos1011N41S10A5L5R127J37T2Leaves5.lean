import ProofLab.Erdos1011N41S10A5L5R127J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse5)
    (cert := [(0, true, 72), (1, true, 60), (2, true, 72), (3, true, 12), (4, true, 12), (5, true, 72), (6, true, 72), (7, true, 60), (8, true, 60), (9, true, 12), (10, true, 12), (11, true, 60), (12, true, 12), (13, true, 30), (14, true, 30), (15, true, 30), (16, true, 4), (17, true, 52), (18, true, 30), (19, true, 72), (20, true, 72), (21, true, 72), (22, true, 72), (23, true, 72), (24, true, 72), (25, true, 72), (26, true, 72), (27, true, 30), (28, true, 30), (29, true, 30), (30, true, 56), (31, true, 30), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 56), (36, true, 30), (37, true, 12), (38, true, 42), (39, true, 42), (40, true, 6), (41, true, 56), (42, true, 42), (43, true, 42), (44, true, 18), (45, true, 12), (46, true, 42), (47, true, 48), (48, true, 56), (49, true, 16), (50, true, 20), (51, true, 4), (52, true, 16), (53, true, 60), (54, true, 42), (55, true, 25), (56, true, 5), (57, true, 6), (58, true, 12), (59, true, 72), (61, true, 72), (62, true, 72), (63, true, 72), (64, true, 72), (65, true, 72), (66, true, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
