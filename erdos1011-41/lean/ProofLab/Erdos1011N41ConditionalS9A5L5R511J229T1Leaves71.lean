import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse71
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf142 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse71)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (13, true, 2), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (26, true, 2), (32, true, 2), (39, true, 2), (41, true, 2), (71, true, 1), (74, true, 2), (75, true, 2), (77, true, 2), (79, true, 2), (80, true, 2), (83, true, 2), (85, true, 4), (88, true, 4), (89, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse71_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf143 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse71)
    (cert := [(0, true, 101), (3, true, 56), (4, true, 31), (7, true, 84), (9, true, 70), (10, true, 84), (11, true, 84), (12, true, 14), (14, true, 28), (15, true, 28), (16, true, 17), (17, true, 17), (20, true, 17), (23, true, 17), (24, true, 17), (25, true, 17), (27, true, 84), (28, true, 14), (29, true, 1), (30, true, 16), (31, true, 14), (32, true, 84), (33, true, 28), (34, true, 84), (35, true, 28), (36, true, 17), (37, true, 42), (38, true, 28), (39, true, 73), (40, true, 73), (41, true, 73), (42, true, 17), (43, true, 17), (44, true, 17), (45, true, 17), (46, true, 17), (47, true, 17), (48, true, 14), (49, true, 17), (50, true, 17), (51, true, 17), (52, true, 17), (53, true, 17), (54, true, 17), (55, true, 14), (56, true, 17), (57, true, 17), (58, true, 1), (59, true, 16), (60, true, 14), (61, true, 17), (62, true, 2), (63, true, 15), (64, true, 17), (65, true, 12), (66, true, 2), (67, true, 10), (68, true, 4), (69, true, 17), (70, true, 14), (71, true, 28), (72, true, 101), (73, true, 101), (74, true, 101), (75, true, 70), (76, true, 101), (77, true, 101), (78, true, 101), (79, true, 17), (80, true, 101), (81, true, 84), (82, true, 17), (83, true, 84), (85, true, 177), (86, true, 84)])
    (bcert := [(102, false, 14), (108, false, 14), (116, false, 14), (356, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse71_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
