import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse4
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse4)
    (cert := [(0, true, 10), (1, true, 12), (2, true, 4), (3, true, 12), (4, true, 56), (7, true, 8), (9, true, 8), (10, true, 4), (11, true, 4), (13, true, 8), (15, true, 64), (16, true, 108), (17, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (23, true, 4), (24, true, 4), (25, true, 16), (28, true, 8), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 32), (34, true, 8), (35, true, 4), (36, true, 2), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 8), (41, true, 32), (42, true, 52), (44, true, 4), (45, true, 12), (46, true, 4), (47, true, 8), (48, true, 112), (52, true, 8), (53, true, 8), (54, true, 8), (58, true, 8), (59, true, 8), (60, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 4), (68, true, 4), (69, true, 4), (71, true, 4), (73, true, 4), (74, true, 4), (75, true, 8), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 8), (105, true, 1), (106, true, 12), (107, true, 12), (108, true, 8), (109, true, 12), (110, true, 12), (111, true, 8), (112, true, 12), (113, true, 24), (114, true, 40), (115, true, 4), (116, true, 4), (117, true, 4), (119, true, 2), (121, false, 32), (122, false, 52), (123, false, 108), (124, false, 64), (125, false, 112), (127, true, 20), (128, true, 8), (129, false, 32), (130, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse4)
    (cert := [(0, true, 30), (1, true, 44), (2, true, 24), (3, true, 44), (5, true, 4), (6, true, 20), (8, true, 4), (9, true, 20), (10, true, 24), (11, true, 24), (12, true, 4), (14, true, 20), (15, true, 152), (16, true, 116), (17, true, 8), (18, true, 4), (19, true, 12), (20, true, 8), (21, true, 8), (22, true, 8), (24, true, 12), (26, true, 24), (27, true, 120), (28, true, 20), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 12), (33, true, 88), (34, true, 20), (35, true, 8), (36, true, 18), (37, true, 8), (38, true, 8), (39, true, 12), (40, true, 20), (41, true, 64), (42, true, 128), (43, true, 4), (44, true, 28), (45, true, 48), (46, true, 28), (47, true, 20), (48, true, 280), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 20), (53, true, 20), (54, true, 20), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 4), (71, true, 12), (72, true, 4), (73, true, 12), (74, true, 12), (75, true, 20), (76, true, 8), (77, true, 8), (78, true, 8), (79, true, 8), (81, true, 8), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 12), (94, true, 12), (95, true, 12), (96, true, 20), (97, true, 20), (98, true, 20), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 8), (103, true, 12), (104, true, 20), (105, true, 9), (106, true, 48), (107, true, 48), (108, true, 40), (109, true, 48), (110, true, 48), (111, true, 40), (112, true, 48), (113, true, 40), (114, true, 128), (115, true, 24), (116, true, 12), (117, true, 8), (118, true, 4), (120, true, 6), (121, false, 64), (122, false, 128), (123, false, 116), (124, false, 152), (125, false, 280), (127, true, 104), (128, true, 48), (129, false, 88), (130, true, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
