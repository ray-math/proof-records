import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse9
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse9)
    (cert := [(16, true, 1), (19, true, 1), (20, true, 1), (86, true, 1), (99, false, 1), (100, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse9)
    (cert := [(0, true, 110), (1, true, 171), (2, true, 141), (3, true, 185), (4, true, 75), (5, true, 163), (6, true, 44), (7, true, 44), (8, true, 55), (9, true, 50), (10, true, 30), (11, true, 25), (12, true, 80), (13, true, 30), (14, true, 20), (15, true, 10), (17, true, 185), (18, true, 185), (21, true, 100), (22, true, 595), (23, true, 105), (24, true, 30), (25, true, 105), (26, true, 30), (27, true, 105), (28, true, 30), (29, true, 80), (30, true, 127), (31, true, 30), (32, true, 22), (33, true, 2025), (34, true, 44), (35, true, 481), (36, true, 105), (37, true, 44), (38, true, 30), (39, true, 66), (40, true, 110), (41, true, 66), (42, true, 80), (43, true, 105), (44, true, 105), (45, true, 30), (46, true, 135), (47, true, 30), (48, true, 105), (49, true, 105), (50, true, 30), (51, true, 135), (52, true, 10), (53, true, 20), (54, true, 105), (55, true, 127), (56, true, 30), (57, true, 135), (58, true, 30), (59, true, 105), (60, true, 105), (61, true, 30), (62, true, 135), (63, true, 30), (64, true, 105), (65, true, 127), (66, true, 10), (67, true, 20), (68, true, 135), (69, true, 30), (70, true, 105), (71, true, 127), (72, true, 30), (73, true, 135), (74, true, 30), (75, true, 127), (76, true, 22), (77, true, 30), (78, true, 22), (79, true, 18), (80, true, 110), (81, true, 110), (82, true, 110), (83, true, 215), (84, true, 135), (85, true, 215), (86, true, 215), (87, true, 215), (88, true, 215), (89, true, 80), (90, true, 30), (91, true, 105), (92, false, 2025), (93, false, 481), (94, false, 595), (95, false, 100), (96, true, 80), (97, true, 66), (99, true, 370), (100, false, 105)])
    (bcert := [(102, false, 22), (108, false, 22), (116, false, 22), (356, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
