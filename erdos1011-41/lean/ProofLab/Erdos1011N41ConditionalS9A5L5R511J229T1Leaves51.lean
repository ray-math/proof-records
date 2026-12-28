import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse51
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse51)
    (cert := [(0, true, 90), (1, true, 48), (2, true, 80), (3, true, 44), (4, true, 32), (5, true, 32), (6, true, 60), (7, true, 20), (9, true, 60), (10, true, 20), (16, true, 40), (17, true, 40), (18, true, 80), (19, true, 80), (22, true, 420), (23, true, 36), (24, true, 80), (26, true, 80), (28, true, 80), (30, true, 70), (32, true, 16), (33, true, 80), (36, true, 16), (37, true, 328), (38, true, 32), (39, true, 80), (40, true, 32), (41, true, 44), (42, true, 36), (43, true, 48), (44, true, 32), (45, true, 128), (46, true, 128), (47, true, 128), (48, true, 388), (50, true, 80), (52, true, 80), (53, true, 80), (55, true, 500), (57, true, 80), (59, true, 80), (60, true, 80), (63, true, 16), (65, true, 80), (67, true, 80), (69, true, 80), (72, true, 80), (73, true, 80), (74, true, 80), (77, true, 16), (78, true, 80), (79, true, 80), (81, true, 80), (84, true, 16), (85, true, 80), (86, true, 80), (87, true, 80), (90, true, 16), (92, true, 16), (93, true, 80), (94, true, 16), (95, true, 19), (96, true, 160), (97, true, 160), (98, true, 160), (99, true, 160), (100, true, 160), (101, true, 160), (102, true, 160), (103, true, 160), (104, true, 160), (105, true, 80), (106, true, 80), (109, true, 10), (110, false, 328), (111, true, 80), (113, true, 336), (114, false, 388), (115, false, 420), (116, true, 36), (117, false, 500), (119, true, 160)])
    (bcert := [(102, false, 16), (108, false, 16), (116, false, 16), (356, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse51_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse51)
    (cert := [(0, true, 120), (1, true, 88), (2, true, 120), (4, true, 32), (5, true, 32), (6, true, 40), (8, true, 40), (9, true, 40), (11, true, 40), (12, true, 80), (13, true, 80), (14, true, 20), (15, true, 20), (20, true, 20), (21, true, 20), (22, true, 736), (23, true, 80), (24, true, 40), (25, true, 40), (26, true, 40), (27, true, 40), (28, true, 40), (29, true, 40), (31, true, 70), (32, true, 16), (33, true, 40), (34, true, 36), (35, true, 4), (36, true, 16), (37, true, 488), (38, true, 32), (39, true, 120), (40, true, 32), (42, true, 80), (43, true, 48), (44, true, 32), (45, true, 88), (46, true, 88), (47, true, 128), (48, true, 428), (49, true, 40), (50, true, 80), (51, true, 80), (53, true, 80), (54, true, 40), (55, true, 460), (56, true, 40), (57, true, 80), (58, true, 44), (59, true, 36), (60, true, 80), (61, true, 40), (62, true, 40), (64, true, 16), (65, true, 80), (66, true, 80), (68, true, 80), (70, true, 40), (71, true, 40), (72, true, 80), (73, true, 80), (74, true, 80), (75, true, 40), (76, true, 40), (77, true, 16), (78, true, 80), (79, true, 80), (80, true, 80), (82, true, 40), (83, true, 40), (84, true, 16), (85, true, 80), (86, true, 80), (87, true, 80), (88, true, 40), (89, true, 16), (91, true, 40), (92, true, 16), (93, true, 80), (94, true, 16), (95, true, 19), (96, true, 160), (97, true, 160), (98, true, 160), (99, true, 120), (100, true, 50), (101, true, 120), (102, true, 160), (103, true, 160), (104, true, 160), (105, true, 80), (106, true, 40), (107, true, 40), (108, true, 10), (110, false, 488), (111, true, 120), (113, true, 256), (114, false, 428), (115, false, 736), (116, true, 80), (117, false, 460), (118, true, 160)])
    (bcert := [(102, false, 16), (108, false, 16), (116, false, 16), (356, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse51_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
