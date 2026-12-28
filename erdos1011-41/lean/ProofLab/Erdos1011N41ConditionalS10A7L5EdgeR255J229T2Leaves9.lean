import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse9
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse9)
    (cert := [(0, true, 30), (3, true, 10), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 20), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 30), (23, true, 30), (24, true, 30), (25, true, 20), (26, true, 40), (27, true, 30), (28, true, 410), (31, true, 30), (32, true, 30), (33, true, 60), (34, true, 40), (36, true, 60), (37, true, 24), (38, true, 66), (40, true, 19), (41, true, 17), (42, true, 54), (43, true, 9), (44, true, 49), (46, true, 18), (47, true, 2), (48, true, 15), (49, true, 75), (50, true, 5), (51, true, 65), (53, true, 60), (55, true, 60), (57, true, 60), (58, true, 20), (59, true, 40), (61, true, 60), (63, true, 120), (64, true, 30), (65, true, 30), (67, true, 30), (68, true, 40), (69, true, 40), (70, true, 40), (72, true, 40), (73, true, 40), (74, false, 60), (78, true, 40), (79, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse9)
    (cert := [(0, true, 14), (1, true, 2), (2, true, 1), (4, true, 1), (5, true, 1), (6, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (27, true, 1), (29, true, 14), (30, true, 12), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 2), (35, true, 2), (38, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (44, true, 1), (45, true, 1), (48, true, 1), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (56, true, 2), (59, true, 2), (60, true, 2), (62, true, 4), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 2), (70, true, 1), (71, true, 2), (72, true, 2), (73, true, 1), (74, false, 1), (78, true, 2), (79, true, 14), (80, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse9_subset r hr

end ProofLab.Erdos1011N41
