import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse40
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse40)
    (cert := [(0, true, 126), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 20), (5, true, 56), (8, true, 20), (9, true, 56), (13, true, 20), (14, true, 90), (15, true, 90), (17, true, 252), (18, true, 70), (19, true, 20), (20, true, 56), (21, true, 90), (23, true, 20), (24, true, 56), (26, true, 20), (27, true, 56), (30, true, 70), (31, true, 10), (32, true, 10), (33, true, 14), (34, true, 42), (36, true, 566), (37, true, 60), (38, true, 20), (39, true, 56), (40, true, 126), (41, true, 126), (42, true, 146), (44, true, 438), (45, true, 20), (46, true, 20), (47, true, 56), (49, true, 76), (50, true, 56), (54, true, 20), (55, true, 20), (56, true, 56), (58, true, 76), (59, true, 14), (60, true, 42), (64, true, 20), (65, true, 20), (66, true, 56), (68, true, 76), (69, true, 56), (73, true, 20), (74, true, 20), (75, true, 56), (76, true, 76), (77, true, 56), (81, true, 20), (82, true, 20), (83, true, 56), (84, true, 76), (86, true, 56), (90, true, 20), (91, true, 20), (92, true, 14), (93, true, 28), (94, true, 14), (95, true, 76), (96, true, 56), (100, true, 20), (101, true, 56), (103, true, 35), (104, true, 126), (105, true, 126), (106, true, 126), (107, true, 146), (108, true, 146), (109, true, 146), (110, true, 146), (111, true, 146), (112, true, 76), (113, true, 70), (115, true, 56), (116, true, 20), (118, false, 566), (119, false, 60), (120, true, 70), (121, true, 90), (122, true, 126), (123, true, 272), (124, false, 56), (125, false, 252), (126, false, 438), (128, true, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse40_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse40)
    (cert := [(0, true, 16), (1, true, 14), (2, true, 8), (3, true, 14), (5, true, 2), (6, true, 2), (7, true, 4), (9, true, 2), (10, true, 6), (11, true, 8), (12, true, 8), (16, true, 6), (17, true, 44), (18, true, 8), (20, true, 2), (21, true, 34), (22, true, 6), (24, true, 2), (25, true, 6), (27, true, 2), (28, true, 26), (29, true, 6), (30, true, 6), (34, true, 2), (35, true, 6), (36, true, 4), (37, true, 40), (39, true, 2), (40, true, 10), (41, true, 10), (42, true, 16), (43, true, 6), (44, true, 66), (47, true, 2), (48, true, 2), (50, true, 2), (51, true, 6), (52, true, 6), (53, true, 6), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 6), (62, true, 6), (63, true, 6), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 6), (71, true, 6), (72, true, 6), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 6), (79, true, 6), (80, true, 6), (83, true, 2), (85, true, 2), (86, true, 2), (87, true, 6), (88, true, 6), (89, true, 6), (93, true, 2), (95, true, 2), (96, true, 2), (97, true, 6), (98, true, 6), (99, true, 6), (101, true, 2), (102, true, 6), (103, true, 3), (104, true, 16), (105, true, 16), (106, true, 16), (107, true, 16), (108, true, 16), (109, true, 16), (110, true, 16), (111, true, 16), (112, true, 36), (113, true, 8), (114, true, 6), (115, true, 2), (117, true, 2), (118, false, 4), (119, false, 40), (120, true, 8), (121, true, 34), (122, true, 10), (123, true, 26), (124, false, 2), (125, false, 44), (126, false, 66), (127, true, 16), (128, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse40_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
