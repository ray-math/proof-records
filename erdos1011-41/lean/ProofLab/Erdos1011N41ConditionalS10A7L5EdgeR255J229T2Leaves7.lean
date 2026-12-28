import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Sparse7
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse7)
    (cert := [(3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 3), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (32, true, 4), (33, true, 4), (35, true, 3), (36, true, 4), (37, true, 3), (38, true, 4), (39, true, 3), (40, true, 7), (50, true, 4), (52, true, 19), (55, true, 4), (56, true, 4), (57, true, 11), (67, true, 8), (69, true, 8), (75, true, 8), (78, true, 8), (80, true, 8), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (99, true, 2), (101, true, 1), (102, true, 1), (106, true, 1), (107, true, 1), (109, false, 15), (114, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse7)
    (cert := [(0, true, 125), (1, true, 123), (2, true, 123), (3, true, 123), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 124), (11, true, 124), (12, true, 124), (13, true, 124), (14, true, 62), (15, true, 125), (16, true, 125), (17, true, 125), (18, true, 125), (19, true, 125), (20, true, 125), (21, true, 125), (22, true, 125), (23, true, 125), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 93), (33, true, 93), (34, true, 1), (38, true, 93), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 62), (48, true, 124), (49, true, 1), (50, true, 93), (51, true, 1271), (53, true, 93), (54, true, 1), (56, true, 93), (57, true, 65), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 186), (65, true, 1), (66, true, 92), (67, true, 187), (68, true, 122), (69, true, 122), (70, true, 35), (71, true, 1), (72, true, 91), (73, true, 216), (74, true, 30), (76, true, 31), (77, true, 32), (78, true, 97), (79, true, 150), (80, true, 186), (81, true, 1), (82, true, 1), (83, true, 186), (84, true, 1), (85, true, 1), (86, true, 186), (87, true, 1), (88, true, 186), (89, true, 1), (90, true, 62), (91, true, 124), (92, true, 186), (96, true, 372), (97, true, 94), (98, true, 93), (100, true, 93), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 124), (105, true, 124), (106, true, 124), (107, true, 124), (108, true, 1), (109, false, 65), (116, false, 1271)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a7l5edge_R255J229t2_sparse7_subset r hr

end ProofLab.Erdos1011N41
