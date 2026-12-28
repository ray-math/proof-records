import ProofLab.Erdos1011N41S9A5L5R255J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t3_sparse1)
    (cert := [(12, true, 2), (16, true, 6), (23, true, 1), (25, true, 1), (28, true, 1), (30, true, 3), (43, true, 1), (50, false, 6)])
    (bcert := [(201, false, 1), (358, false, 1), (364, false, 1), (372, false, 1), (453, false, 1), (484, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t3_sparse1)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 15), (3, true, 5), (4, true, 20), (5, true, 5), (6, true, 20), (7, true, 20), (8, true, 15), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 4), (14, true, 20), (15, true, 15), (17, true, 20), (18, true, 15), (19, true, 10), (20, true, 15), (21, true, 20), (22, true, 5), (24, true, 4), (26, true, 4), (27, true, 4), (29, true, 4), (31, true, 8), (32, true, 16), (33, true, 15), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 10), (41, true, 10), (42, true, 5), (43, true, 4), (44, true, 1), (45, true, 20), (46, true, 16), (47, true, 15), (49, true, 20), (50, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
