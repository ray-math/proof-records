import ProofLab.Erdos1011N41S9A4L5R125J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t2_sparse1)
    (cert := [(0, true, 60), (2, true, 60), (4, true, 60), (5, true, 60), (7, true, 54), (9, true, 60), (10, true, 6), (11, true, 6), (12, true, 60), (13, true, 54), (14, true, 27), (15, true, 27), (16, true, 27), (18, true, 33), (20, true, 40), (22, true, 6), (23, true, 6), (24, true, 40), (25, true, 60), (27, true, 6), (28, true, 60), (29, true, 408), (31, true, 6), (33, true, 60), (34, true, 6), (36, true, 100), (38, true, 6), (41, true, 100), (42, true, 2), (44, true, 4), (45, true, 54), (46, true, 52), (49, true, 6), (50, true, 54), (52, true, 48), (53, true, 4), (54, true, 20), (55, true, 60), (56, true, 20), (57, true, 60), (58, true, 40), (59, true, 100), (61, true, 6), (63, true, 54), (64, true, 52), (65, true, 6), (66, true, 44), (67, true, 60), (68, true, 54), (70, true, 60), (71, true, 60), (72, false, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t2_sparse1)
    (cert := [(0, true, 29), (1, true, 48), (2, true, 29), (3, true, 19), (6, true, 19), (8, true, 48), (9, true, 48), (11, true, 10), (14, true, 38), (15, true, 38), (17, true, 10), (18, true, 10), (19, true, 38), (20, true, 24), (21, true, 10), (23, true, 10), (25, true, 24), (26, true, 48), (27, true, 10), (28, true, 48), (30, true, 48), (32, true, 10), (33, true, 48), (34, true, 10), (35, true, 336), (37, true, 72), (38, true, 10), (39, true, 48), (40, true, 24), (43, true, 10), (45, true, 12), (46, true, 48), (47, true, 18), (48, true, 4), (49, true, 10), (50, true, 38), (51, true, 16), (52, true, 28), (56, true, 72), (58, true, 72), (60, true, 72), (62, true, 10), (63, true, 48), (64, true, 34), (65, true, 10), (66, true, 26), (67, true, 48), (68, true, 48), (69, true, 48), (70, true, 48), (71, true, 48), (72, true, 48), (73, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
