import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse22
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse22)
    (cert := [(4, true, 1), (5, true, 1), (6, true, 1), (7, true, 2), (9, true, 2), (10, true, 24), (11, true, 2), (12, true, 2), (15, true, 9), (17, true, 2), (18, true, 2), (21, true, 13), (23, true, 11), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 10), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 11), (39, true, 13), (40, true, 24), (41, true, 2), (43, true, 2), (45, true, 39), (48, true, 39), (50, true, 33), (62, true, 13), (75, true, 2), (76, true, 11), (82, true, 13), (88, true, 13), (91, true, 11), (92, true, 2), (94, true, 13), (104, true, 2), (107, false, 24), (110, false, 13), (111, false, 33), (112, false, 9), (114, true, 4), (115, true, 13), (116, false, 65)])
    (bcert := [(102, false, 13), (108, false, 13), (110, false, 24), (116, false, 13), (118, false, 24), (356, false, 13), (358, false, 24), (364, false, 24), (366, false, 39)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse22)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 2), (3, true, 3), (7, true, 4), (8, true, 3), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 9), (16, true, 4), (17, true, 4), (18, true, 16), (19, true, 39), (20, true, 4), (21, true, 20), (22, true, 4), (23, true, 13), (24, true, 4), (25, true, 4), (35, true, 2), (37, true, 1), (38, true, 4), (39, true, 1), (40, true, 3), (41, true, 2), (42, true, 27), (43, true, 2), (44, true, 3), (46, true, 16), (47, true, 3), (49, true, 4), (50, true, 60), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 12), (59, true, 4), (60, true, 4), (61, true, 4), (63, true, 1), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 1), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 1), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 1), (89, true, 4), (90, true, 1), (93, true, 4), (94, true, 1), (95, true, 8), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 17), (102, true, 8), (103, true, 6), (104, true, 4), (105, true, 4), (106, true, 2), (107, false, 3), (108, false, 27), (110, false, 20), (111, false, 60), (112, false, 9), (113, false, 39), (114, true, 20), (115, true, 17), (116, true, 14), (117, false, 16)])
    (bcert := [(102, false, 1), (108, false, 1), (116, false, 1), (356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
