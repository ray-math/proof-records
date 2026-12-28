import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse19
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse19)
    (cert := [(3, true, 1), (6, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 17), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (26, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (40, true, 1), (41, true, 14), (43, true, 1), (46, true, 30), (47, true, 14), (49, true, 16), (50, true, 1), (51, true, 1), (53, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (59, true, 1), (60, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (78, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (87, true, 1), (88, false, 15), (89, true, 30), (92, true, 1), (93, true, 1), (94, false, 16), (98, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse19)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 12), (4, true, 14), (5, true, 14), (6, true, 16), (7, true, 14), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 48), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 16), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 16), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (41, true, 14), (42, true, 14), (44, true, 14), (45, true, 14), (46, true, 88), (47, true, 70), (48, true, 14), (49, true, 32), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 14), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 16), (61, true, 16), (62, true, 28), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 22), (67, true, 28), (68, true, 28), (69, true, 30), (70, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 14), (78, true, 2), (79, true, 7), (80, true, 16), (81, true, 16), (82, true, 16), (83, true, 14), (84, true, 14), (85, true, 14), (86, true, 14), (87, true, 2), (88, false, 86), (89, true, 74), (90, true, 14), (91, true, 14), (93, true, 32), (94, false, 32), (97, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse19_subset r hr

end ProofLab.Erdos1011N41
