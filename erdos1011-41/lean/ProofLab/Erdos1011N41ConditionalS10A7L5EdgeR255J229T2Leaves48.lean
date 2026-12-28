import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse48
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse48)
    (cert := [(0, true, 34), (2, true, 30), (3, true, 30), (5, true, 34), (6, true, 30), (8, true, 34), (11, true, 34), (12, true, 34), (13, true, 34), (14, true, 34), (15, true, 34), (16, true, 34), (17, true, 102), (18, true, 34), (19, true, 34), (20, true, 12), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 2), (26, true, 2), (27, true, 4), (28, true, 4), (29, true, 15), (30, true, 15), (31, true, 4), (32, true, 15), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (41, true, 4), (42, true, 15), (44, true, 30), (45, true, 15), (46, true, 4), (47, true, 15), (48, true, 30), (49, true, 30), (50, true, 4), (51, true, 34), (52, true, 68), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 34), (58, true, 4), (59, true, 4), (61, true, 4), (62, true, 30), (63, true, 15), (64, true, 15), (65, true, 15), (66, true, 30), (68, true, 68), (69, true, 4), (73, true, 15), (74, true, 15), (75, true, 19), (76, true, 19), (77, true, 7), (78, true, 30), (81, true, 4), (82, true, 4), (84, true, 4), (85, true, 4), (87, true, 4), (89, true, 4), (93, true, 30), (96, true, 4), (99, true, 15), (100, true, 30), (101, true, 30), (102, true, 30), (103, true, 30), (104, true, 30), (105, true, 4), (107, true, 30), (108, false, 68), (109, true, 30), (111, true, 30), (112, true, 30), (113, true, 34), (116, true, 23), (117, true, 30), (118, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse48)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 5), (6, true, 20), (7, true, 20), (8, true, 5), (9, true, 20), (10, true, 10), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (29, true, 15), (30, true, 15), (32, true, 15), (39, true, 10), (40, true, 20), (42, true, 15), (43, true, 190), (45, true, 15), (47, true, 15), (53, true, 15), (60, true, 30), (63, true, 23), (64, true, 22), (67, true, 26), (68, true, 19), (70, true, 21), (71, true, 41), (72, true, 3), (74, true, 7), (75, true, 5), (76, true, 5), (77, true, 35), (78, true, 20), (79, true, 4), (80, true, 6), (83, true, 30), (86, true, 30), (88, true, 30), (90, true, 10), (91, true, 20), (92, true, 30), (94, true, 60), (95, true, 15), (97, true, 15), (98, true, 15), (101, true, 20), (102, true, 20), (103, true, 20), (104, true, 20), (108, true, 15), (109, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse48_subset r hr

end ProofLab.Erdos1011N41
