import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse55
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf110 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse55)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 6), (4, true, 2), (5, true, 2), (6, true, 10), (8, true, 2), (9, true, 2), (11, true, 4), (12, true, 4), (13, true, 10), (14, true, 8), (15, true, 8), (17, true, 6), (19, true, 2), (22, true, 2), (25, true, 4), (27, true, 4), (28, true, 10), (29, true, 4), (30, true, 6), (32, true, 4), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 10), (37, true, 2), (45, true, 2), (53, true, 2), (58, true, 2), (62, true, 2), (66, true, 2), (67, true, 1), (68, true, 8), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 8), (73, true, 8), (74, true, 4), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 4), (79, false, 4), (80, true, 10), (82, true, 12), (83, true, 10), (84, true, 8), (85, true, 18)])
    (bcert := [(102, false, 2), (108, false, 2), (116, false, 2), (356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse55_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf111 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse55)
    (cert := [(0, true, 40), (3, true, 20), (4, true, 10), (6, true, 40), (7, true, 30), (8, true, 38), (9, true, 20), (10, true, 14), (11, true, 40), (12, true, 40), (16, true, 20), (18, true, 34), (19, true, 32), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 2), (24, true, 20), (26, true, 40), (27, true, 40), (29, true, 40), (31, true, 96), (35, true, 96), (38, true, 16), (39, true, 16), (40, true, 8), (41, true, 2), (42, true, 10), (43, true, 10), (44, true, 10), (46, true, 24), (47, true, 8), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 32), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (59, true, 32), (60, true, 10), (61, true, 8), (62, true, 24), (63, true, 10), (64, true, 10), (65, true, 5), (66, true, 22), (68, true, 40), (69, true, 40), (70, true, 40), (72, true, 30), (73, true, 40), (74, true, 40), (75, true, 40), (76, true, 6), (77, true, 40), (79, true, 40), (80, false, 160)])
    (bcert := [(102, false, 32), (108, false, 32), (110, false, 24), (116, false, 32), (118, false, 24), (356, false, 32), (358, false, 24), (364, false, 24), (366, false, 96)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse55_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
