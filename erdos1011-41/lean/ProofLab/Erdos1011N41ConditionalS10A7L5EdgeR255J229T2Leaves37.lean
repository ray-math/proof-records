import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse37
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse37)
    (cert := [(0, true, 70), (2, true, 10), (4, true, 5), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 10), (27, true, 5), (28, true, 70), (29, true, 60), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 10), (37, true, 6), (38, true, 6), (39, true, 3), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 10), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 1), (50, true, 11), (52, true, 10), (54, true, 10), (56, true, 10), (58, true, 10), (59, true, 10), (61, true, 20), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 10), (67, true, 10), (68, true, 10), (70, true, 5), (72, true, 5), (74, true, 70), (75, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse37)
    (cert := [(0, true, 2), (1, true, 1), (3, true, 2), (5, true, 1), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 9), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 2), (27, true, 1), (30, true, 12), (31, true, 2), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 2), (36, true, 12), (37, true, 1), (38, true, 1), (39, true, 1), (42, true, 3), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (59, true, 2), (60, true, 4), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (66, true, 2), (69, true, 2), (70, true, 2), (72, true, 1), (75, true, 14), (76, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse37_subset r hr

end ProofLab.Erdos1011N41
