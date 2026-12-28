import ProofLab.Erdos1011N41S8L7R215J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R215J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R215J21t2_sparse2)
    (cert := [(0, true, 90), (1, true, 3), (2, true, 65), (3, true, 14), (4, true, 95), (5, true, 32), (6, true, 46), (7, true, 60), (8, true, 95), (9, true, 46), (10, true, 60), (11, true, 60), (12, true, 49), (13, true, 14), (14, true, 75), (15, true, 90), (16, true, 81), (17, true, 46), (18, true, 35), (19, true, 46), (20, true, 35), (21, true, 30), (22, true, 8), (23, true, 16), (24, true, 25), (25, true, 46), (26, true, 14), (27, true, 15), (28, true, 79), (29, true, 44), (30, true, 14), (31, true, 92), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 30), (36, true, 14), (37, true, 32), (38, true, 90), (39, true, 60), (40, true, 30), (41, true, 35), (42, true, 35), (43, true, 35), (44, true, 90), (45, true, 81), (46, true, 95)])
    (bcert := [(1156, false, 35), (1157, false, 35), (1158, false, 35), (1160, false, 35), (1161, false, 35), (1284, false, 35), (1285, false, 35), (1286, false, 35)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R215J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
