import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse18
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse18)
    (cert := [(0, true, 82), (1, true, 66), (2, true, 10), (3, true, 66), (4, true, 8), (8, true, 66), (9, true, 74), (10, true, 58), (11, true, 66), (18, true, 16), (19, true, 16), (21, true, 16), (22, true, 66), (23, true, 78), (25, true, 16), (27, true, 82), (28, true, 66), (29, true, 16), (30, true, 16), (38, true, 66), (44, true, 16), (47, true, 72), (49, true, 8), (52, true, 74), (54, true, 8), (56, true, 66), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 16), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 16), (68, true, 8), (69, true, 6), (70, true, 2), (71, true, 8), (72, true, 8), (74, true, 8), (75, true, 8), (76, true, 16), (77, true, 8), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 16), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 2), (88, true, 6), (90, true, 8), (91, true, 8), (92, true, 16), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 4), (97, true, 4), (99, true, 8), (100, true, 8), (101, true, 16), (102, true, 8), (103, true, 8), (104, true, 8), (106, true, 8), (108, true, 8), (109, true, 8), (111, true, 33), (112, true, 82), (113, true, 82), (114, true, 82), (115, true, 82), (116, true, 82), (117, true, 82), (118, true, 16), (119, true, 82), (120, true, 82), (121, true, 56), (122, true, 8), (123, true, 8), (125, false, 72), (126, false, 78), (127, true, 66), (128, true, 74), (129, true, 148), (130, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse18)
    (cert := [(5, true, 3), (6, true, 3), (7, true, 3), (8, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 50), (16, true, 6), (17, true, 6), (20, true, 5), (24, true, 6), (26, true, 28), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 8), (39, true, 3), (40, true, 3), (41, true, 6), (42, true, 11), (43, true, 11), (45, true, 28), (46, true, 50), (47, true, 50), (48, true, 6), (50, true, 6), (51, true, 96), (53, true, 84), (55, true, 28), (73, true, 28), (89, true, 28), (98, true, 28), (105, true, 28), (107, true, 28), (110, true, 28), (121, true, 6), (124, false, 50), (125, false, 50), (126, true, 6), (127, false, 28), (128, false, 28), (129, false, 5), (132, false, 152)])
    (bcert := [(102, false, 28), (108, false, 28), (110, false, 50), (116, false, 28), (118, false, 50), (356, false, 28), (358, false, 56), (364, false, 50), (366, false, 78)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
