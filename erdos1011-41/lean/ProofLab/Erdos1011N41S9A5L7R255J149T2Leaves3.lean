import ProofLab.Erdos1011N41S9A5L7R255J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse3)
    (cert := [(0, true, 10), (5, true, 8), (7, true, 2), (8, true, 12), (9, true, 6), (10, true, 10), (12, true, 18), (13, true, 6), (14, true, 8), (15, true, 18), (16, true, 56), (17, true, 18), (18, true, 10), (19, true, 18), (20, true, 18), (21, true, 10), (22, true, 18), (24, true, 18), (25, true, 414), (27, true, 18), (28, true, 6), (30, true, 74), (32, true, 18), (33, true, 6), (34, true, 6), (36, true, 6), (37, true, 18), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 4), (43, true, 74), (45, true, 18), (46, true, 18), (47, true, 2), (48, true, 18), (49, true, 18), (50, true, 74), (52, true, 148), (54, true, 18), (55, true, 22), (56, true, 40), (58, true, 3), (59, true, 34), (63, true, 18), (64, true, 18), (66, false, 414)])
    (bcert := [(358, false, 22), (364, false, 22), (388, false, 22), (420, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse3)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 4), (3, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 6), (13, true, 4), (14, true, 4), (15, true, 6), (16, true, 4), (17, true, 4), (19, true, 6), (22, true, 6), (23, true, 2), (24, true, 6), (26, true, 6), (27, true, 6), (28, true, 2), (29, true, 50), (31, true, 10), (32, true, 6), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (42, true, 4), (44, true, 6), (48, true, 10), (51, true, 10), (53, true, 20), (54, true, 6), (57, true, 6), (58, true, 1), (59, true, 4), (60, true, 2), (61, true, 4), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 2), (66, true, 6), (67, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
