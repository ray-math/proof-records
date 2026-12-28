import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse5
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse5)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 65), (26, true, 5), (27, true, 20), (28, true, 5), (29, true, 5), (31, true, 10), (32, true, 6), (33, true, 6), (34, true, 3), (35, true, 6), (36, true, 1), (37, true, 8), (38, true, 6), (39, true, 11), (41, true, 5), (42, true, 15), (43, true, 10), (45, true, 10), (47, true, 10), (49, true, 10), (50, true, 5), (51, true, 5), (52, true, 10), (54, true, 20), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (62, true, 5), (63, true, 5), (65, false, 25), (67, true, 5), (68, true, 5), (69, false, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse5)
    (cert := [(0, true, 70), (1, true, 5), (2, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (24, true, 60), (25, true, 65), (26, true, 5), (27, true, 20), (28, true, 5), (29, true, 5), (30, true, 10), (32, true, 1), (33, true, 6), (34, true, 8), (35, true, 6), (36, true, 6), (37, true, 3), (38, true, 6), (39, true, 11), (40, true, 5), (42, true, 15), (43, true, 10), (44, true, 10), (46, true, 10), (48, true, 10), (50, true, 10), (52, true, 10), (53, true, 20), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (65, false, 25), (67, true, 5), (68, true, 5), (69, true, 60), (70, false, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse5_subset r hr

end ProofLab.Erdos1011N41
