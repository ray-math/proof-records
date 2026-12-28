import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse36
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse36)
    (cert := [(0, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 8), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 1), (22, true, 1), (23, true, 1), (26, true, 1), (28, true, 4), (29, true, 1), (30, true, 1), (31, true, 2), (32, true, 4), (33, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (39, true, 4), (40, true, 4), (41, true, 3), (42, true, 3), (43, true, 2), (44, true, 3), (45, true, 5), (49, true, 2), (50, true, 3), (51, true, 3), (53, true, 2), (62, true, 2), (67, true, 1), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 2), (76, true, 2), (77, false, 4), (79, true, 4), (81, true, 8), (82, true, 2), (83, true, 3), (84, true, 5), (85, true, 3), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse36_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse36)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 5), (6, true, 20), (7, true, 5), (8, true, 20), (9, true, 20), (10, true, 10), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (21, true, 15), (22, true, 15), (23, true, 15), (24, true, 10), (25, true, 20), (26, true, 15), (27, true, 190), (29, true, 15), (30, true, 15), (34, true, 15), (38, true, 30), (41, true, 23), (42, true, 22), (44, true, 26), (45, true, 19), (46, true, 21), (47, true, 41), (48, true, 3), (49, true, 7), (50, true, 5), (51, true, 5), (52, true, 35), (53, true, 20), (54, true, 4), (55, true, 6), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 10), (60, true, 20), (61, true, 30), (63, true, 60), (64, true, 15), (65, true, 15), (66, true, 15), (71, true, 20), (72, true, 20), (73, true, 20), (74, true, 20), (77, true, 15), (79, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse36_subset r hr

end ProofLab.Erdos1011N41
