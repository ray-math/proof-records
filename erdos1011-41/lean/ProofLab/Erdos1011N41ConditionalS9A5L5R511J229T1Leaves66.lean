import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse66
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf132 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse66)
    (cert := [(0, true, 7), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 7), (8, true, 7), (11, true, 1), (12, true, 6), (14, true, 20), (15, true, 20), (18, true, 29), (20, true, 7), (23, true, 7), (25, true, 7), (27, true, 20), (29, true, 7), (31, true, 20), (33, true, 7), (34, true, 27), (35, true, 27), (36, true, 27), (38, true, 20), (39, true, 7), (40, true, 7), (41, true, 7), (46, true, 7), (48, true, 7), (49, true, 7), (54, true, 6), (56, true, 1), (59, true, 7), (60, true, 5), (62, true, 2), (68, true, 7), (69, true, 6), (70, true, 1), (71, true, 7), (75, true, 7), (77, true, 7), (78, true, 7), (83, true, 7), (85, true, 6), (86, true, 1), (87, true, 7), (94, true, 2), (95, true, 5), (97, true, 10), (98, true, 27), (99, true, 27), (100, true, 27), (101, true, 27), (102, true, 27), (103, true, 27), (104, true, 27), (105, true, 27), (106, true, 27), (107, true, 20), (109, true, 7), (110, true, 20), (112, true, 81), (116, true, 40), (117, false, 29), (119, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse66_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf133 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse66)
    (cert := [(0, true, 756), (1, true, 678), (2, true, 494), (3, true, 678), (6, true, 78), (7, true, 184), (9, true, 78), (10, true, 184), (13, true, 78), (14, true, 494), (15, true, 494), (16, true, 126), (17, true, 58), (18, true, 1340), (19, true, 494), (20, true, 78), (21, true, 494), (22, true, 184), (23, true, 78), (24, true, 184), (25, true, 78), (26, true, 184), (28, true, 494), (29, true, 78), (30, true, 184), (31, true, 494), (32, true, 1472), (33, true, 78), (34, true, 572), (35, true, 756), (36, true, 572), (37, true, 184), (39, true, 78), (40, true, 78), (42, true, 78), (43, true, 184), (44, true, 184), (45, true, 184), (46, true, 78), (47, true, 78), (50, true, 78), (51, true, 184), (52, true, 184), (53, true, 184), (55, true, 78), (57, true, 26), (58, true, 52), (61, true, 78), (63, true, 10), (64, true, 174), (65, true, 68), (66, true, 116), (67, true, 184), (68, true, 78), (69, true, 78), (71, true, 78), (72, true, 184), (73, true, 184), (74, true, 184), (75, true, 78), (76, true, 78), (78, true, 78), (79, true, 184), (80, true, 184), (81, true, 184), (82, true, 78), (84, true, 78), (87, true, 78), (88, true, 136), (89, true, 48), (90, true, 184), (91, true, 184), (92, true, 52), (93, true, 26), (96, true, 184), (97, true, 247), (98, true, 756), (99, true, 756), (100, true, 756), (101, true, 756), (102, true, 262), (103, true, 756), (104, true, 756), (105, true, 756), (106, true, 756), (107, true, 494), (108, true, 184), (109, true, 78), (110, true, 494), (112, true, 1900), (113, false, 1472), (114, true, 494), (116, true, 988), (117, false, 1340), (118, true, 494)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse66_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
