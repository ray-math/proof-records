import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse25
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse25)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 5), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 10), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (29, true, 15), (30, true, 15), (32, true, 15), (39, true, 10), (40, true, 20), (42, true, 15), (43, true, 205), (46, true, 15), (48, true, 15), (58, true, 30), (60, true, 23), (61, true, 22), (63, true, 26), (64, true, 19), (67, true, 21), (68, true, 41), (69, true, 3), (70, true, 7), (71, true, 5), (72, true, 5), (73, true, 35), (74, true, 20), (75, true, 4), (76, true, 6), (80, true, 30), (84, true, 30), (87, true, 30), (89, true, 10), (90, true, 20), (92, true, 30), (94, true, 60), (95, true, 15), (97, true, 15), (100, true, 15), (103, true, 20), (104, true, 20), (105, true, 20), (106, true, 20), (111, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse25)
    (cert := [(0, true, 521), (2, true, 74), (5, true, 3), (6, true, 74), (7, true, 74), (8, true, 74), (9, true, 77), (10, true, 71), (11, true, 46), (13, true, 77), (14, true, 77), (15, true, 77), (16, true, 105), (17, true, 77), (18, true, 77), (19, true, 77), (20, true, 77), (21, true, 77), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 37), (30, true, 37), (31, true, 3), (32, true, 37), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 74), (41, true, 3), (42, true, 37), (44, true, 518), (45, true, 444), (46, true, 37), (47, true, 3), (48, true, 37), (49, true, 28), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 2), (55, true, 1), (56, true, 3), (57, true, 74), (59, true, 3), (60, true, 37), (61, true, 37), (62, true, 37), (63, true, 37), (64, true, 65), (65, true, 9), (66, true, 3), (68, true, 74), (71, true, 40), (72, true, 40), (73, true, 31), (74, true, 74), (77, true, 3), (78, true, 3), (79, true, 74), (81, true, 3), (82, true, 3), (83, true, 74), (85, true, 3), (86, true, 74), (88, true, 3), (90, true, 74), (91, true, 74), (93, true, 148), (95, true, 30), (96, true, 10), (98, true, 6), (99, true, 31), (100, true, 37), (101, true, 74), (102, true, 74), (104, true, 74), (106, true, 74), (107, true, 3), (109, false, 28), (111, true, 518), (112, false, 444)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse25_subset r hr

end ProofLab.Erdos1011N41
