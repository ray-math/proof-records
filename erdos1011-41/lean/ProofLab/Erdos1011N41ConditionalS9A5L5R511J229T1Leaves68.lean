import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse68
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse68)
    (cert := [(0, true, 28), (1, true, 26), (2, true, 14), (3, true, 26), (4, true, 2), (5, true, 10), (6, true, 2), (7, true, 2), (8, true, 12), (9, true, 14), (10, true, 14), (11, true, 2), (12, true, 12), (13, true, 72), (14, true, 14), (15, true, 2), (16, true, 28), (17, true, 12), (18, true, 2), (19, true, 12), (20, true, 2), (21, true, 14), (22, true, 12), (25, true, 14), (26, true, 2), (27, true, 12), (28, true, 14), (29, true, 96), (30, true, 2), (31, true, 16), (32, true, 28), (33, true, 16), (34, true, 12), (35, true, 82), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 8), (47, true, 12), (48, true, 12), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 12), (53, true, 12), (54, true, 12), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 12), (65, true, 12), (66, true, 12), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 2), (74, true, 12), (75, true, 7), (76, true, 28), (77, true, 28), (78, true, 28), (79, true, 28), (80, true, 28), (81, true, 28), (82, true, 28), (83, true, 28), (84, true, 28), (85, true, 14), (86, true, 12), (87, true, 2), (88, true, 14), (90, true, 60), (91, false, 96), (92, true, 14), (93, true, 28), (96, false, 72), (97, false, 82), (98, false, 14), (100, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse68_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse68)
    (cert := [(21, true, 1), (23, true, 1), (24, true, 1), (84, true, 1), (98, false, 1), (99, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse68_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
