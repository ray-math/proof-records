import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse26
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse26)
    (cert := [(0, true, 11), (1, true, 1), (2, true, 5), (3, true, 1), (6, true, 11), (9, true, 1), (11, true, 6), (12, true, 6), (15, true, 11), (16, true, 11), (17, true, 11), (18, true, 3), (19, true, 11), (20, true, 11), (22, true, 6), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 3), (28, true, 5), (29, true, 6), (30, true, 5), (31, true, 6), (32, true, 4), (33, true, 5), (35, true, 6), (36, true, 5), (37, true, 4), (38, true, 2), (39, true, 3), (41, true, 3), (42, true, 2), (44, true, 1), (45, true, 3), (46, true, 3), (48, true, 3), (49, true, 11), (50, true, 11), (51, true, 11), (52, true, 10), (53, true, 5), (54, true, 11), (55, true, 11), (56, true, 11), (57, true, 11), (58, true, 11), (59, true, 5), (60, false, 5), (61, false, 5), (62, true, 11), (63, false, 3), (64, false, 2), (67, true, 22), (68, true, 22)])
    (bcert := [(102, false, 3), (108, false, 3), (116, false, 3), (356, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse26)
    (cert := [(0, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (17, true, 1), (18, true, 1), (21, true, 1), (23, true, 1), (24, true, 1), (27, true, 1), (29, true, 1), (30, true, 2), (31, true, 1), (34, true, 5), (37, true, 3), (38, true, 1), (39, true, 1), (40, true, 1), (43, true, 1), (45, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (61, false, 2), (62, true, 1), (63, false, 1), (64, false, 1), (65, true, 2), (71, false, 7)])
    (bcert := [(102, false, 1), (108, false, 1), (110, false, 1), (116, false, 1), (118, false, 1), (356, false, 1), (358, false, 1), (364, false, 1), (366, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
