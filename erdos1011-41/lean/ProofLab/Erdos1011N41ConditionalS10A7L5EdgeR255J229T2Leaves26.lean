import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse26
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse26)
    (cert := [(0, true, 35), (2, true, 34), (4, true, 35), (5, true, 34), (6, true, 34), (7, true, 34), (8, true, 31), (9, true, 24), (10, true, 33), (11, true, 35), (12, true, 35), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 35), (19, true, 35), (20, true, 156), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 17), (29, true, 17), (30, true, 1), (31, true, 17), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 34), (40, true, 1), (41, true, 17), (43, true, 204), (44, true, 34), (45, true, 17), (46, true, 1), (47, true, 17), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 34), (56, true, 1), (57, true, 204), (59, true, 17), (60, true, 17), (61, true, 17), (65, true, 51), (66, true, 1), (69, true, 17), (70, true, 17), (71, true, 18), (72, true, 18), (73, true, 15), (74, true, 34), (75, true, 1), (76, true, 1), (77, true, 34), (79, true, 1), (80, true, 1), (81, true, 34), (83, true, 1), (84, true, 34), (86, true, 1), (87, true, 34), (89, true, 34), (90, true, 68), (92, true, 10), (93, true, 8), (95, true, 4), (96, true, 11), (97, true, 2), (98, true, 17), (99, true, 34), (100, true, 34), (102, true, 34), (103, true, 34), (104, true, 1), (109, true, 238), (110, false, 204)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse26)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 1), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 11), (28, true, 1), (29, true, 1), (31, true, 1), (39, true, 2), (41, true, 1), (42, true, 13), (45, true, 1), (47, true, 1), (55, true, 2), (58, true, 2), (60, true, 1), (61, true, 2), (62, true, 13), (63, true, 1), (64, true, 1), (65, true, 1), (67, true, 1), (68, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 2), (78, true, 2), (82, true, 2), (85, true, 2), (88, true, 2), (89, true, 2), (91, true, 4), (92, true, 1), (94, true, 1), (98, true, 1), (99, true, 2), (101, true, 2), (102, true, 2), (103, true, 1), (108, true, 13), (110, true, 2), (111, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse26_subset r hr

end ProofLab.Erdos1011N41
