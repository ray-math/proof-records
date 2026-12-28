import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse20
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse20)
    (cert := [(0, true, 80), (1, true, 36), (2, true, 16), (3, true, 40), (4, true, 80), (5, true, 24), (6, true, 24), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 312), (13, true, 20), (14, true, 40), (15, true, 20), (16, true, 20), (19, true, 320), (20, true, 20), (21, true, 112), (22, true, 20), (23, true, 352), (24, true, 40), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 40), (31, true, 20), (32, true, 20), (33, true, 30), (34, true, 20), (35, true, 32), (36, true, 40), (37, true, 20), (38, true, 12), (39, true, 220), (40, true, 24), (41, true, 32), (42, true, 24), (43, true, 40), (44, true, 20), (45, true, 16), (46, true, 80), (47, true, 36), (48, true, 404), (49, true, 20), (50, true, 40), (51, true, 40), (52, true, 40), (53, true, 20), (54, true, 60), (55, true, 20), (56, true, 40), (57, true, 20), (58, true, 20), (59, true, 12), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 20), (64, true, 20), (65, true, 40), (66, true, 40), (67, true, 40), (68, true, 20), (69, true, 20), (70, true, 12), (71, true, 40), (72, true, 40), (73, true, 40), (74, true, 20), (75, true, 20), (76, true, 12), (77, true, 40), (78, true, 40), (79, true, 40), (80, true, 20), (81, true, 12), (82, true, 20), (83, true, 12), (84, true, 40), (85, true, 12), (86, true, 3), (87, true, 80), (88, true, 60), (89, true, 80), (90, true, 50), (91, true, 60), (92, true, 80), (93, true, 392), (94, true, 80), (95, true, 60), (96, true, 40), (97, true, 20), (98, true, 20), (99, true, 10), (100, false, 220), (101, false, 32), (103, false, 112), (104, false, 404), (105, false, 332), (106, false, 320), (107, false, 20), (108, true, 56), (110, true, 392), (111, true, 60)])
    (bcert := [(102, false, 12), (108, false, 12), (116, false, 12), (356, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse20)
    (cert := [(15, true, 1), (17, true, 1), (18, true, 1), (93, true, 1), (107, false, 1), (109, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
