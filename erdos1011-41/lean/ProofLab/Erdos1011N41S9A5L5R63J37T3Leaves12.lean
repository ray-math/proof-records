import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse12)
    (cert := [(0, true, 16), (3, true, 20), (4, true, 16), (5, true, 36), (6, true, 14), (7, true, 36), (8, true, 22), (9, true, 36), (11, true, 54), (12, true, 36), (13, true, 16), (14, true, 4), (15, true, 20), (16, true, 36), (18, true, 36), (20, true, 20), (21, true, 90), (22, true, 376), (23, true, 36), (24, true, 36), (25, true, 244), (28, true, 36), (29, true, 340), (30, true, 56), (31, true, 56), (34, true, 56), (35, true, 90), (36, true, 20), (37, true, 36), (39, true, 56), (41, true, 20), (42, true, 36), (43, true, 36), (44, true, 18), (45, true, 36), (47, true, 146), (48, true, 90), (49, true, 146), (51, true, 22), (53, true, 16), (55, true, 12), (56, true, 118), (57, true, 22), (58, true, 90), (59, true, 36), (60, true, 18), (61, true, 36), (63, true, 11), (64, true, 34), (65, true, 36), (67, true, 36), (70, true, 376), (71, true, 36), (73, true, 36), (75, true, 36), (77, false, 340), (78, false, 244)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse12)
    (cert := [(1, true, 34), (2, true, 36), (3, true, 36), (5, true, 36), (8, true, 36), (9, true, 36), (10, true, 26), (11, true, 54), (12, true, 36), (13, true, 10), (15, true, 10), (16, true, 6), (17, true, 30), (18, true, 10), (19, true, 36), (21, true, 90), (22, true, 360), (23, true, 36), (24, true, 36), (26, true, 36), (27, true, 192), (28, true, 36), (29, true, 324), (30, true, 46), (32, true, 46), (33, true, 46), (35, true, 90), (36, true, 26), (37, true, 20), (38, true, 30), (40, true, 16), (42, true, 46), (43, true, 36), (44, true, 36), (45, true, 18), (46, true, 6), (47, true, 130), (48, true, 90), (50, true, 136), (52, true, 2), (54, true, 136), (57, true, 2), (58, true, 90), (59, true, 36), (61, true, 36), (62, true, 18), (63, true, 1), (64, true, 44), (66, true, 36), (67, true, 2), (70, true, 360), (71, true, 36), (73, true, 36), (75, true, 36), (77, false, 324), (78, true, 36), (79, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
