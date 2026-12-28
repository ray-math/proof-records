import ProofLab.Erdos1011N41S8L5R125J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse4)
    (cert := [(0, true, 30), (1, true, 18), (2, true, 30), (3, true, 6), (4, true, 12), (5, true, 12), (6, true, 6), (7, true, 6), (8, true, 54), (9, true, 6), (10, true, 12), (11, true, 18), (12, true, 30), (13, true, 18), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 6), (19, true, 6), (20, true, 2), (21, true, 5), (22, true, 4), (23, true, 3), (24, true, 6), (25, true, 3), (26, true, 54), (27, true, 54), (28, true, 30), (29, true, 30), (30, true, 54), (31, true, 6), (32, true, 25), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 24), (42, true, 24), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 54), (47, true, 18)])
    (bcert := [(108, false, 6), (116, false, 6), (1126, false, 24), (1134, false, 24), (1142, false, 24), (1158, false, 24), (1190, false, 24), (1222, false, 24), (1252, false, 24), (1253, false, 24), (1254, false, 23), (1256, false, 24), (1260, false, 24), (1262, false, 23), (1268, false, 24), (1270, false, 23), (1272, false, 24), (1284, false, 24), (1285, false, 24), (1286, false, 23), (1316, false, 24), (1317, false, 24), (1318, false, 23), (1348, false, 24), (1349, false, 24), (1350, false, 23)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
