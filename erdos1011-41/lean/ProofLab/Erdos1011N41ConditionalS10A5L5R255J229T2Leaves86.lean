import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse86
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf172 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse86)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 7), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 7), (12, true, 1), (13, true, 6), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 3), (26, true, 4), (27, true, 2), (28, true, 5), (29, true, 1), (30, true, 6), (31, true, 7), (32, true, 7), (33, true, 12), (34, true, 12), (35, true, 6), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 20), (40, true, 12), (41, true, 12), (42, true, 6), (43, true, 2), (44, true, 22), (45, true, 5), (46, true, 2), (47, true, 7), (48, true, 7), (49, true, 7), (50, true, 7), (51, true, 7), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 6), (56, true, 1), (57, true, 7), (58, true, 3), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 13), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 60), (68, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse86_subset r hr

end ProofLab.Erdos1011N41
