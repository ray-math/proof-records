import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse63
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse63)
    (cert := [(0, true, 44), (2, true, 70), (3, true, 42), (4, true, 70), (5, true, 214), (6, true, 16), (7, true, 28), (8, true, 16), (9, true, 28), (10, true, 348), (11, true, 16), (12, true, 172), (14, true, 28), (15, true, 266), (17, true, 16), (18, true, 28), (20, true, 390), (21, true, 42), (22, true, 16), (24, true, 28), (25, true, 16), (27, true, 28), (29, true, 42), (30, true, 16), (32, true, 28), (33, true, 42), (34, true, 224), (35, true, 16), (36, true, 58), (37, true, 86), (38, true, 58), (39, true, 28), (40, true, 16), (41, true, 10), (42, true, 6), (43, true, 16), (44, true, 28), (46, true, 28), (47, true, 28), (48, true, 16), (49, true, 16), (50, true, 16), (51, true, 28), (52, true, 14), (53, true, 14), (54, true, 28), (55, true, 16), (56, true, 16), (57, true, 16), (58, true, 28), (60, true, 10), (61, true, 18), (62, true, 28), (63, true, 16), (64, true, 16), (65, true, 16), (66, true, 28), (67, true, 28), (69, true, 28), (70, true, 16), (71, true, 4), (72, true, 12), (73, true, 16), (74, true, 28), (76, true, 28), (79, true, 28), (80, true, 16), (81, true, 16), (82, true, 16), (83, true, 14), (84, true, 14), (85, true, 28), (88, true, 28), (89, true, 16), (90, true, 28), (92, true, 21), (93, true, 86), (94, true, 86), (95, true, 86), (96, true, 86), (97, true, 86), (98, true, 86), (99, true, 606), (100, true, 86), (101, true, 86), (102, true, 42), (103, true, 28), (104, true, 16), (105, true, 42), (107, true, 202), (108, false, 224), (110, false, 348), (111, false, 172), (113, true, 432), (114, false, 266)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse63_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse63)
    (cert := [(0, true, 7), (1, true, 20), (2, true, 7), (3, true, 20), (4, true, 27), (5, true, 20), (7, true, 7), (9, true, 7), (13, true, 3), (14, true, 4), (16, true, 20), (19, true, 7), (20, true, 20), (21, true, 20), (23, true, 7), (26, true, 2), (28, true, 5), (29, true, 20), (31, true, 7), (33, true, 20), (34, true, 56), (36, true, 20), (37, true, 27), (38, true, 20), (39, true, 7), (44, true, 7), (45, true, 6), (46, true, 1), (47, true, 7), (51, true, 7), (52, true, 1), (53, true, 6), (54, true, 7), (59, true, 7), (60, true, 7), (62, true, 7), (66, true, 7), (68, true, 7), (69, true, 7), (75, true, 7), (77, true, 1), (78, true, 6), (79, true, 7), (84, true, 7), (86, true, 1), (87, true, 6), (88, true, 7), (91, true, 7), (92, true, 10), (93, true, 27), (94, true, 27), (95, true, 27), (96, true, 27), (97, true, 27), (98, true, 27), (99, true, 27), (100, true, 27), (101, true, 27), (102, true, 20), (103, true, 7), (105, true, 20), (107, true, 67), (108, false, 56), (113, true, 40), (114, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse63_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
