import ProofLab.Erdos1011N41S8L7R127J21T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse8)
    (cert := [(0, true, 324), (1, true, 180), (2, true, 306), (3, true, 54), (4, true, 288), (5, true, 252), (6, true, 216), (7, true, 36), (8, true, 180), (9, true, 72), (10, true, 270), (11, true, 180), (12, true, 252), (13, true, 18), (14, true, 252), (15, true, 113), (16, true, 252), (17, true, 113), (18, true, 36), (19, true, 25), (20, true, 21), (21, true, 54), (22, true, 180), (23, true, 113), (24, true, 25), (25, true, 21), (26, true, 46), (27, true, 72), (28, true, 46), (29, true, 113), (30, true, 46), (31, true, 46), (32, true, 35), (33, true, 11), (34, true, 54), (35, true, 23), (36, true, 67), (37, true, 288), (38, true, 180), (39, true, 36), (40, true, 36), (41, true, 54), (42, true, 72), (43, true, 54), (44, true, 18), (45, true, 36), (46, true, 36), (47, true, 36), (48, true, 18), (49, true, 270), (50, true, 180), (51, true, 252), (52, true, 180), (53, true, 252), (54, true, 252)])
    (bcert := [(1252, false, 36), (1253, false, 36), (1254, false, 36), (1256, false, 36), (1257, false, 36), (1260, false, 36), (1262, false, 36), (1268, false, 36), (1269, false, 36), (1272, false, 36), (1273, false, 36), (1284, false, 36), (1316, false, 36)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
