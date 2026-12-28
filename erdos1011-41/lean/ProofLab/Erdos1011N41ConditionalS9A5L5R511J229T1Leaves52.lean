import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse52
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf104 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse52)
    (cert := [(0, true, 28), (2, true, 12), (5, true, 20), (6, true, 20), (7, true, 16), (8, true, 12), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 4), (16, true, 8), (17, true, 40), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 18), (23, true, 4), (24, true, 8), (26, true, 4), (27, true, 36), (28, true, 8), (29, true, 20), (30, true, 8), (31, true, 8), (32, true, 12), (33, true, 8), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 44), (38, true, 8), (39, true, 4), (40, true, 4), (41, true, 8), (42, true, 20), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 4), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 4), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 4), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 4), (62, true, 4), (64, true, 8), (65, true, 4), (66, true, 5), (67, true, 28), (68, true, 28), (69, true, 28), (70, true, 28), (71, true, 10), (72, true, 28), (73, true, 32), (74, true, 28), (75, true, 28), (76, true, 20), (77, true, 8), (79, true, 2), (80, false, 36), (81, true, 20), (83, true, 48), (84, false, 44), (85, false, 40), (86, true, 8), (87, true, 20), (88, false, 4)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse52_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf105 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse52)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 6), (3, true, 2), (4, true, 2), (5, true, 10), (6, true, 2), (8, true, 2), (9, true, 4), (10, true, 4), (14, true, 8), (15, true, 10), (18, true, 8), (22, true, 6), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 4), (29, true, 10), (30, true, 4), (32, true, 6), (33, true, 4), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 2), (42, true, 10), (46, true, 2), (53, true, 2), (57, true, 2), (61, true, 2), (63, true, 2), (65, true, 2), (66, true, 1), (67, true, 10), (68, true, 10), (69, true, 8), (70, true, 8), (71, true, 2), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (78, true, 4), (80, false, 2), (81, true, 10), (83, true, 12), (84, false, 2), (86, true, 8), (87, true, 10), (88, true, 18)])
    (bcert := [(102, false, 2), (108, false, 2), (116, false, 2), (356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse52_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
