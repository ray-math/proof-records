import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse34
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse34)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 5), (3, true, 3), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 31), (14, true, 53), (15, true, 4), (16, true, 4), (17, true, 33), (20, true, 4), (21, true, 16), (22, true, 4), (23, true, 2), (24, true, 1), (26, true, 4), (27, true, 1), (28, true, 31), (29, true, 2), (30, true, 7), (31, true, 2), (32, true, 4), (33, true, 1), (34, true, 2), (35, true, 8), (36, true, 3), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 1), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 1), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 1), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 1), (60, true, 1), (61, true, 4), (62, true, 1), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 41), (72, true, 22), (73, true, 4), (74, true, 4), (76, true, 2), (77, false, 31), (78, false, 7), (79, true, 53), (80, false, 4), (81, true, 4), (82, false, 31), (84, true, 8), (85, true, 6), (86, false, 16), (87, false, 33)])
    (bcert := [(102, false, 1), (108, false, 1), (116, false, 1), (356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse34_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse34)
    (cert := [(0, true, 20), (1, true, 12), (2, true, 12), (4, true, 20), (5, true, 8), (6, true, 8), (9, true, 4), (11, true, 20), (12, true, 20), (16, true, 4), (18, true, 24), (19, true, 20), (23, true, 10), (25, true, 4), (27, true, 4), (28, true, 12), (29, true, 8), (30, true, 20), (31, true, 8), (34, true, 12), (35, true, 20), (36, true, 12), (37, true, 20), (44, true, 4), (51, true, 4), (55, true, 4), (59, true, 4), (60, true, 4), (62, true, 4), (63, true, 1), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 24), (71, true, 20), (72, true, 10), (73, true, 20), (75, true, 10), (77, false, 12), (78, false, 20), (80, false, 4), (81, true, 20), (83, false, 4), (84, true, 40), (85, true, 12), (87, true, 44)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse34_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
