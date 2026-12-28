import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse2)
    (cert := [(0, true, 4), (2, true, 53), (3, true, 4), (4, true, 4), (6, true, 4), (8, true, 20), (11, true, 24), (13, true, 24), (15, true, 24), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 16), (25, true, 92), (26, true, 92), (27, true, 141), (29, true, 24), (30, true, 24), (32, true, 53), (33, true, 29), (34, true, 29), (35, true, 53), (36, true, 88), (41, true, 24), (43, true, 24), (45, true, 10), (46, true, 14), (47, true, 4), (48, true, 20), (49, true, 24), (51, true, 29), (52, true, 19), (53, true, 24), (55, true, 19), (56, true, 29), (58, true, 49), (59, true, 48), (61, true, 4), (62, true, 20), (64, true, 20), (65, true, 4), (67, true, 24), (69, true, 12), (70, true, 4), (71, true, 4), (72, false, 16), (73, false, 73), (74, false, 92), (75, true, 92), (76, true, 141), (77, true, 164), (78, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse2)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 15), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 16), (9, true, 6), (10, true, 15), (11, true, 3), (12, true, 6), (13, true, 15), (14, true, 3), (15, true, 7), (16, true, 8), (17, true, 9), (18, true, 8), (20, true, 8), (22, true, 8), (24, true, 24), (28, true, 9), (29, true, 15), (30, true, 9), (31, true, 15), (37, true, 1), (38, true, 8), (39, true, 15), (40, true, 24), (42, true, 337), (44, true, 24), (46, true, 24), (48, true, 24), (50, true, 24), (52, true, 48), (54, true, 24), (57, true, 48), (58, true, 7), (60, true, 48), (61, true, 8), (63, true, 16), (66, true, 24), (68, true, 24), (69, true, 12), (70, true, 8), (71, true, 8), (72, false, 24), (73, false, 31), (79, false, 337)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
