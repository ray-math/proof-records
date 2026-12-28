import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse64
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf128 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse64)
    (cert := [(9, true, 1), (14, true, 1), (15, true, 1), (84, true, 1), (96, false, 1), (97, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse64_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf129 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse64)
    (cert := [(0, true, 26), (1, true, 16), (2, true, 10), (3, true, 16), (4, true, 10), (5, true, 6), (6, true, 10), (7, true, 6), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 4), (13, true, 2), (16, true, 66), (17, true, 80), (18, true, 10), (19, true, 10), (20, true, 44), (21, true, 6), (22, true, 10), (23, true, 6), (24, true, 60), (25, true, 10), (26, true, 6), (27, true, 10), (28, true, 10), (29, true, 6), (30, true, 10), (31, true, 30), (32, true, 10), (33, true, 20), (34, true, 26), (35, true, 20), (36, true, 6), (37, true, 128), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 6), (48, true, 2), (49, true, 4), (50, true, 6), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 10), (76, true, 6), (77, true, 5), (78, true, 26), (79, true, 26), (80, true, 36), (81, true, 16), (82, true, 26), (83, true, 26), (84, true, 26), (85, true, 26), (86, true, 86), (87, true, 10), (88, true, 6), (89, true, 10), (90, true, 10), (92, true, 66), (93, false, 30), (94, true, 80), (96, true, 20), (97, false, 66), (98, false, 44), (99, false, 128), (100, false, 10), (101, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse64_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
