import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse20
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse20)
    (cert := [(4, true, 14), (5, true, 2), (6, true, 14), (7, true, 14), (8, true, 16), (10, true, 14), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 48), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 16), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 16), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (41, true, 14), (42, true, 14), (44, true, 14), (45, true, 14), (46, true, 88), (47, true, 70), (48, true, 14), (49, true, 32), (51, true, 2), (52, true, 14), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 16), (61, true, 16), (63, true, 28), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 22), (71, true, 28), (73, true, 28), (75, true, 30), (76, true, 2), (77, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (84, true, 2), (87, true, 14), (89, true, 2), (91, true, 7), (93, true, 16), (94, true, 16), (95, true, 16), (96, true, 14), (97, true, 14), (98, true, 14), (99, true, 14), (100, true, 2), (101, false, 86), (102, true, 74), (103, true, 14), (104, true, 14), (106, true, 32), (107, false, 32), (109, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse20)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 12), (28, true, 1), (29, true, 1), (31, true, 1), (39, true, 2), (41, true, 1), (43, true, 15), (44, true, 1), (46, true, 1), (48, true, 2), (50, true, 2), (58, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 13), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 2), (78, true, 2), (81, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (87, true, 4), (88, true, 1), (90, true, 1), (92, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (103, true, 2), (105, true, 15), (107, true, 2), (108, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse20_subset r hr

end ProofLab.Erdos1011N41
