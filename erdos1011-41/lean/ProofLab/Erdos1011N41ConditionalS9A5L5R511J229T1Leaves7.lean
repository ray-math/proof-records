import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse7
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse7)
    (cert := [(0, true, 80), (1, true, 8), (2, true, 28), (3, true, 36), (4, true, 40), (5, true, 20), (6, true, 120), (7, true, 40), (8, true, 372), (9, true, 24), (10, true, 24), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 60), (17, true, 20), (18, true, 40), (19, true, 360), (20, true, 452), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 332), (26, true, 40), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 30), (32, true, 12), (34, true, 20), (35, true, 20), (36, true, 40), (37, true, 32), (38, true, 16), (39, true, 24), (40, true, 340), (41, true, 24), (42, true, 36), (43, true, 40), (44, true, 36), (45, true, 40), (46, true, 60), (47, true, 20), (48, true, 20), (49, true, 40), (50, true, 320), (52, true, 20), (53, true, 20), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 20), (58, true, 12), (59, true, 20), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 20), (64, true, 20), (65, true, 40), (66, true, 40), (67, true, 40), (68, true, 20), (69, true, 12), (70, true, 20), (71, true, 40), (72, true, 40), (73, true, 40), (74, true, 20), (75, true, 12), (76, true, 20), (77, true, 40), (78, true, 40), (79, true, 40), (80, true, 12), (81, true, 20), (82, true, 12), (83, true, 40), (84, true, 12), (85, true, 3), (86, true, 60), (87, true, 80), (88, true, 80), (89, true, 60), (90, true, 80), (91, true, 80), (92, true, 120), (93, true, 392), (94, true, 50), (95, true, 40), (96, true, 20), (97, true, 20), (98, true, 10), (100, false, 16), (101, false, 340), (102, false, 452), (103, false, 360), (104, true, 60), (105, true, 16), (106, false, 60), (107, false, 20), (108, false, 20), (109, false, 352), (110, false, 320)])
    (bcert := [(102, false, 12), (108, false, 12), (116, false, 12), (356, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse7)
    (cert := [(0, true, 20), (2, true, 12), (3, true, 12), (4, true, 20), (6, true, 40), (7, true, 20), (8, true, 64), (9, true, 8), (10, true, 8), (16, true, 20), (20, true, 68), (25, true, 44), (31, true, 10), (33, true, 4), (37, true, 4), (38, true, 12), (39, true, 8), (40, true, 20), (41, true, 8), (42, true, 12), (43, true, 20), (44, true, 12), (46, true, 20), (51, true, 20), (58, true, 4), (69, true, 4), (75, true, 4), (80, true, 4), (82, true, 4), (84, true, 4), (85, true, 1), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (90, true, 20), (91, true, 20), (92, true, 40), (93, true, 64), (94, true, 10), (95, true, 20), (99, true, 10), (100, false, 12), (101, false, 20), (102, false, 68), (104, true, 20), (105, true, 12), (106, false, 20), (109, false, 44), (110, true, 20)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
