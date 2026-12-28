import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse13
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse13)
    (cert := [(0, true, 30), (2, true, 40), (3, true, 10), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 20), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 30), (22, true, 30), (23, true, 30), (24, true, 20), (25, true, 40), (26, true, 30), (27, true, 410), (30, true, 30), (31, true, 30), (32, true, 60), (33, true, 40), (35, true, 60), (36, true, 24), (37, true, 66), (39, true, 19), (40, true, 17), (41, true, 54), (42, true, 9), (43, true, 49), (45, true, 18), (46, true, 2), (47, true, 15), (48, true, 75), (49, true, 5), (50, true, 65), (52, true, 60), (54, true, 60), (56, true, 60), (57, true, 20), (58, true, 40), (60, true, 60), (62, true, 120), (63, true, 30), (64, true, 30), (66, true, 30), (67, true, 40), (68, true, 40), (69, true, 40), (70, true, 40), (71, true, 40), (72, false, 60), (75, true, 40), (77, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse13)
    (cert := [(0, true, 14), (1, true, 1), (2, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (26, true, 1), (28, true, 14), (29, true, 12), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 2), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 1), (44, true, 1), (47, true, 1), (48, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 4), (63, true, 1), (65, true, 1), (66, true, 1), (67, true, 2), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (72, false, 1), (75, true, 2), (77, true, 14), (78, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse13_subset r hr

end ProofLab.Erdos1011N41
