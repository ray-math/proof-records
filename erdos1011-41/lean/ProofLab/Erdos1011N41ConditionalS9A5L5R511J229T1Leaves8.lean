import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse8
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse8)
    (cert := [(0, true, 30), (1, true, 12), (2, true, 2), (3, true, 10), (4, true, 60), (5, true, 8), (6, true, 8), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 50), (13, true, 10), (14, true, 20), (15, true, 74), (16, true, 10), (17, true, 130), (18, true, 264), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 20), (25, true, 94), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 14), (34, true, 20), (35, true, 10), (36, true, 4), (37, true, 82), (38, true, 8), (40, true, 8), (41, true, 20), (42, true, 10), (43, true, 2), (44, true, 30), (45, true, 12), (46, true, 20), (47, true, 10), (48, true, 20), (49, true, 10), (50, true, 120), (52, true, 10), (53, true, 20), (54, true, 20), (55, true, 20), (56, true, 10), (57, true, 10), (58, true, 4), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 10), (63, true, 10), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 10), (68, true, 10), (69, true, 4), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 10), (74, true, 10), (75, true, 4), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 10), (80, true, 4), (81, true, 10), (82, true, 4), (83, true, 20), (84, true, 4), (85, true, 1), (86, true, 20), (87, true, 30), (88, true, 30), (89, true, 20), (90, true, 30), (91, true, 30), (92, true, 144), (93, true, 20), (94, true, 20), (95, true, 10), (96, true, 10), (97, true, 10), (99, false, 82), (101, false, 264), (102, false, 130), (103, true, 20), (104, true, 22), (105, false, 60), (106, false, 74), (108, true, 104), (109, false, 120)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse8)
    (cert := [(0, true, 20), (1, true, 12), (2, true, 12), (3, true, 20), (4, true, 20), (5, true, 8), (6, true, 8), (15, true, 24), (18, true, 4), (25, true, 44), (26, true, 20), (31, true, 10), (33, true, 4), (36, true, 4), (37, true, 12), (38, true, 8), (39, true, 20), (40, true, 8), (43, true, 12), (44, true, 20), (45, true, 12), (46, true, 20), (51, true, 20), (58, true, 4), (69, true, 4), (75, true, 4), (80, true, 4), (82, true, 4), (84, true, 4), (85, true, 1), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (90, true, 20), (91, true, 20), (92, true, 44), (93, true, 20), (94, true, 10), (95, true, 20), (98, true, 10), (99, false, 12), (100, false, 20), (101, false, 4), (103, true, 20), (104, true, 12), (106, false, 24), (108, true, 64), (109, true, 20)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
