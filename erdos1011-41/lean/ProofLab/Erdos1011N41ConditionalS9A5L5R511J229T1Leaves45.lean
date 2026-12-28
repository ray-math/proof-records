import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse45
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse45)
    (cert := [(0, true, 8), (4, true, 6), (5, true, 8), (6, true, 38), (7, true, 8), (8, true, 8), (9, true, 8), (11, true, 6), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 4), (17, true, 8), (18, true, 8), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 88), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 72), (32, true, 72), (33, true, 24), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 24), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 24), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 24), (49, true, 2), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 2), (54, true, 2), (55, true, 1), (56, true, 22), (57, true, 8), (58, true, 2), (59, true, 8), (60, true, 2), (61, true, 8), (62, false, 88), (63, true, 8), (64, false, 120)])
    (bcert := [(102, false, 24), (108, false, 24), (110, false, 40), (116, false, 24), (118, false, 40), (356, false, 24), (358, false, 40), (364, false, 40), (366, false, 72)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse45)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 5), (7, true, 1), (8, true, 6), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 11), (26, true, 6), (27, true, 1), (28, true, 1), (30, true, 6), (31, true, 5), (33, true, 3), (38, true, 3), (43, true, 3), (48, true, 3), (50, true, 1), (51, true, 1), (52, true, 1), (56, true, 3), (61, true, 1), (62, false, 11), (63, true, 1), (65, false, 14)])
    (bcert := [(102, false, 3), (108, false, 3), (110, false, 5), (116, false, 3), (356, false, 3), (364, false, 5), (366, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
