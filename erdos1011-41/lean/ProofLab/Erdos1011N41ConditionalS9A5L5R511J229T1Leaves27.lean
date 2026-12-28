import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse27
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse27)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 4), (4, true, 4), (5, true, 12), (6, true, 8), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 28), (14, true, 4), (15, true, 68), (16, true, 8), (17, true, 8), (19, true, 8), (20, true, 2), (21, true, 8), (23, true, 12), (24, true, 36), (25, true, 4), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (31, true, 8), (32, true, 32), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 1), (52, true, 12), (53, true, 12), (54, true, 12), (55, true, 12), (56, true, 12), (57, true, 10), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 4), (62, true, 8), (64, true, 2), (65, false, 12), (66, false, 36), (67, true, 4), (68, false, 68), (69, false, 8), (70, true, 8), (74, false, 8), (75, false, 28), (76, true, 4), (77, false, 32), (78, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse27)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 12), (3, true, 4), (4, true, 4), (5, true, 8), (7, true, 4), (8, true, 4), (10, true, 8), (11, true, 8), (12, true, 4), (13, true, 20), (14, true, 4), (15, true, 44), (16, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (22, true, 4), (23, true, 8), (24, true, 20), (25, true, 4), (26, true, 4), (27, true, 8), (28, true, 4), (30, true, 4), (31, true, 4), (32, true, 20), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 1), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 6), (58, true, 12), (59, true, 8), (60, true, 8), (61, true, 4), (62, true, 4), (63, true, 2), (65, false, 8), (66, false, 20), (67, true, 4), (68, false, 44), (69, false, 8), (70, true, 16), (73, false, 4), (74, false, 4), (75, false, 20), (76, true, 4), (77, false, 20), (78, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
