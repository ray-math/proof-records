import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse49
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse49)
    (cert := [(0, true, 48), (1, true, 4), (2, true, 4), (3, true, 32), (4, true, 4), (5, true, 4), (6, true, 48), (9, true, 48), (10, true, 4), (11, true, 16), (12, true, 16), (17, true, 48), (18, true, 48), (23, true, 56), (33, true, 26), (35, true, 8), (39, true, 4), (40, true, 4), (42, true, 16), (43, true, 16), (44, true, 48), (45, true, 16), (47, true, 24), (48, true, 16), (49, true, 32), (50, true, 32), (51, true, 32), (52, true, 20), (59, true, 48), (66, true, 8), (79, true, 8), (85, true, 8), (91, true, 8), (94, true, 8), (96, true, 8), (97, true, 5), (98, true, 48), (99, true, 48), (100, true, 44), (101, true, 44), (102, true, 18), (103, true, 48), (104, true, 48), (105, true, 48), (106, true, 48), (107, true, 48), (110, true, 22), (112, false, 16), (113, true, 48), (115, true, 72), (116, false, 20), (118, false, 56), (119, true, 96), (120, true, 48)])
    (bcert := [(102, false, 8), (108, false, 8), (116, false, 8), (356, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse49_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf99 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse49)
    (cert := [(0, true, 60), (3, true, 44), (6, true, 60), (7, true, 100), (8, true, 40), (11, true, 16), (12, true, 16), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (19, true, 20), (20, true, 60), (21, true, 20), (22, true, 248), (24, true, 160), (25, true, 20), (26, true, 20), (27, true, 120), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 30), (34, true, 8), (36, true, 20), (37, true, 8), (38, true, 12), (41, true, 8), (42, true, 168), (43, true, 16), (44, true, 60), (45, true, 16), (46, true, 40), (47, true, 24), (48, true, 16), (49, true, 44), (50, true, 44), (51, true, 64), (52, true, 276), (53, true, 20), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 20), (58, true, 424), (60, true, 20), (61, true, 40), (62, true, 40), (63, true, 40), (64, true, 20), (65, true, 20), (67, true, 8), (68, true, 40), (69, true, 40), (70, true, 40), (71, true, 20), (72, true, 20), (73, true, 40), (74, true, 12), (75, true, 28), (76, true, 40), (77, true, 20), (78, true, 20), (79, true, 8), (80, true, 40), (81, true, 40), (82, true, 40), (83, true, 20), (84, true, 20), (86, true, 8), (87, true, 40), (88, true, 40), (89, true, 40), (90, true, 20), (92, true, 8), (93, true, 20), (94, true, 8), (95, true, 40), (96, true, 8), (97, true, 7), (98, true, 80), (99, true, 80), (100, true, 80), (101, true, 30), (102, true, 60), (103, true, 60), (104, true, 140), (105, true, 200), (106, true, 80), (107, true, 40), (108, true, 20), (109, true, 20), (111, true, 10), (112, false, 168), (113, true, 60), (115, true, 128), (116, false, 276), (117, false, 248), (118, true, 160), (119, false, 424), (121, false, 60), (123, false, 120)])
    (bcert := [(102, false, 8), (108, false, 8), (116, false, 8), (356, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse49_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
