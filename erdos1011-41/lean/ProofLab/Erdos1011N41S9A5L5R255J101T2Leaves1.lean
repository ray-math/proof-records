import ProofLab.Erdos1011N41S9A5L5R255J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse1)
    (cert := [(7, true, 2), (17, true, 6), (20, true, 2), (39, true, 2), (42, true, 2), (49, true, 1), (55, false, 8)])
    (bcert := [(358, false, 2), (364, false, 2), (366, false, 2), (457, false, 2), (484, false, 2), (486, false, 2), (492, false, 2), (494, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 7), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 2), (18, true, 3), (19, true, 2), (21, true, 74), (22, true, 10), (23, true, 1), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 10), (28, true, 10), (29, true, 20), (30, true, 3), (31, true, 3), (32, true, 6), (33, true, 3), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 2), (40, true, 1), (41, true, 1), (43, true, 6), (44, true, 3), (45, true, 3), (46, true, 6), (47, true, 6), (48, true, 1), (50, true, 4), (51, true, 3), (56, false, 74)])
    (bcert := [(358, false, 3), (364, false, 3), (372, false, 3), (484, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
