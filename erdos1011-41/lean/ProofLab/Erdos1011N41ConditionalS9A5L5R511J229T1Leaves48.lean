import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse48
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse48)
    (cert := [(0, true, 32), (1, true, 10), (2, true, 35), (3, true, 35), (4, true, 35), (5, true, 5), (6, true, 20), (7, true, 15), (8, true, 12), (10, true, 10), (11, true, 5), (12, true, 12), (16, true, 15), (17, true, 8), (18, true, 4), (19, true, 35), (20, true, 35), (23, true, 40), (24, true, 155), (25, true, 15), (26, true, 12), (28, true, 15), (29, true, 12), (31, true, 15), (32, true, 12), (34, true, 20), (35, true, 15), (36, true, 12), (38, true, 344), (39, true, 20), (40, true, 15), (41, true, 12), (42, true, 32), (43, true, 47), (44, true, 32), (45, true, 75), (46, true, 15), (48, true, 15), (49, true, 12), (50, true, 27), (51, true, 12), (54, true, 15), (56, true, 15), (57, true, 12), (58, true, 27), (59, true, 4), (60, true, 8), (62, true, 15), (64, true, 15), (65, true, 12), (67, true, 27), (68, true, 12), (70, true, 15), (72, true, 15), (73, true, 12), (74, true, 27), (75, true, 12), (77, true, 15), (79, true, 15), (80, true, 12), (81, true, 27), (82, true, 12), (84, true, 15), (86, true, 15), (87, true, 12), (89, true, 27), (90, true, 12), (92, true, 15), (94, true, 12), (96, true, 10), (97, true, 32), (98, true, 32), (99, true, 32), (100, true, 47), (101, true, 27), (102, true, 47), (103, true, 47), (104, true, 47), (105, true, 47), (106, true, 20), (107, true, 12), (109, true, 15), (110, false, 344), (111, true, 20), (113, true, 111), (114, false, 75), (115, false, 40), (116, false, 155), (118, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse48_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse48)
    (cert := [(0, true, 10), (1, true, 6), (2, true, 10), (3, true, 10), (4, true, 6), (8, true, 4), (9, true, 4), (12, true, 4), (13, true, 4), (14, true, 6), (15, true, 6), (17, true, 2), (18, true, 2), (21, true, 2), (22, true, 2), (23, true, 70), (24, true, 26), (26, true, 4), (27, true, 4), (29, true, 4), (30, true, 4), (32, true, 4), (33, true, 4), (34, true, 6), (36, true, 4), (37, true, 4), (38, true, 56), (39, true, 10), (41, true, 8), (42, true, 10), (43, true, 10), (44, true, 14), (45, true, 30), (47, true, 4), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 4), (53, true, 38), (55, true, 4), (57, true, 8), (58, true, 8), (60, true, 8), (61, true, 4), (63, true, 4), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 4), (71, true, 4), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 4), (78, true, 4), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 4), (85, true, 4), (87, true, 2), (88, true, 6), (89, true, 8), (90, true, 8), (91, true, 4), (93, true, 4), (95, true, 8), (96, true, 3), (97, true, 14), (98, true, 14), (99, true, 14), (100, true, 10), (101, true, 4), (102, true, 10), (103, true, 14), (104, true, 14), (105, true, 14), (106, true, 6), (107, true, 4), (108, true, 4), (110, false, 56), (111, true, 10), (113, true, 34), (114, false, 30), (115, false, 70), (116, false, 26), (117, true, 12), (118, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse48_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
