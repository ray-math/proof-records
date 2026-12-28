import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse41
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse41)
    (cert := [(0, true, 112), (2, true, 75), (3, true, 70), (4, true, 75), (7, true, 37), (9, true, 5), (10, true, 37), (11, true, 5), (12, true, 70), (13, true, 70), (15, true, 5), (16, true, 139), (17, true, 70), (18, true, 37), (20, true, 5), (21, true, 37), (23, true, 5), (24, true, 37), (25, true, 70), (26, true, 70), (27, true, 5), (29, true, 70), (30, true, 33), (31, true, 4), (33, true, 5), (34, true, 82), (35, true, 25), (37, true, 37), (38, true, 107), (39, true, 107), (40, true, 112), (42, true, 5), (43, true, 226), (46, true, 37), (47, true, 37), (49, true, 37), (50, true, 5), (52, true, 5), (54, true, 5), (55, true, 37), (57, true, 37), (58, true, 23), (59, true, 14), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 37), (65, true, 33), (66, true, 4), (68, true, 37), (69, true, 5), (72, true, 5), (74, true, 5), (75, true, 37), (77, true, 37), (78, true, 37), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 37), (85, true, 37), (87, true, 37), (88, true, 5), (91, true, 5), (93, true, 5), (94, true, 14), (95, true, 23), (97, true, 37), (98, true, 37), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 37), (105, true, 5), (107, true, 35), (108, true, 112), (109, true, 112), (110, true, 112), (111, true, 112), (112, true, 112), (113, true, 112), (114, true, 112), (115, true, 112), (116, true, 42), (117, true, 70), (118, true, 5), (119, true, 37), (120, false, 82), (121, false, 25), (122, true, 70), (124, true, 107), (125, true, 219), (126, false, 37), (127, false, 139), (128, false, 226), (129, true, 140), (130, true, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse41)
    (cert := [(0, true, 8), (1, true, 5), (2, true, 7), (3, true, 6), (4, true, 7), (5, true, 5), (6, true, 6), (7, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (14, true, 1), (16, true, 7), (17, true, 6), (18, true, 1), (19, true, 6), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 1), (27, true, 1), (28, true, 6), (30, true, 1), (32, true, 1), (35, true, 8), (36, true, 1), (39, true, 7), (40, true, 3), (41, true, 7), (42, true, 1), (44, true, 6), (45, true, 1), (47, true, 1), (48, true, 1), (50, true, 1), (51, true, 1), (53, true, 1), (55, true, 1), (56, true, 1), (58, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (64, true, 1), (65, true, 1), (67, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (75, true, 1), (76, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (83, true, 1), (84, true, 1), (86, true, 1), (89, true, 1), (90, true, 1), (92, true, 1), (95, true, 1), (96, true, 1), (98, true, 1), (99, true, 1), (101, true, 1), (102, true, 1), (104, true, 1), (106, true, 1), (107, true, 3), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 8), (112, true, 2), (113, true, 8), (114, true, 8), (115, true, 8), (116, true, 8), (117, true, 6), (118, true, 1), (119, true, 1), (121, false, 8), (122, true, 6), (123, true, 6), (125, true, 17), (126, false, 1), (127, false, 7), (128, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
