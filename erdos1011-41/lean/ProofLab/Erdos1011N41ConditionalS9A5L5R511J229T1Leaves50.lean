import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse50
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse50)
    (cert := [(0, true, 60), (1, true, 44), (2, true, 60), (3, true, 60), (4, true, 16), (5, true, 16), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 80), (11, true, 20), (12, true, 20), (13, true, 20), (16, true, 208), (17, true, 20), (18, true, 20), (19, true, 120), (20, true, 40), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 30), (26, true, 8), (27, true, 20), (28, true, 8), (29, true, 12), (30, true, 8), (31, true, 168), (32, true, 16), (33, true, 60), (34, true, 16), (35, true, 40), (36, true, 24), (37, true, 16), (38, true, 44), (39, true, 44), (40, true, 64), (41, true, 356), (42, true, 20), (43, true, 40), (44, true, 40), (45, true, 40), (46, true, 20), (47, true, 384), (48, true, 20), (49, true, 40), (50, true, 40), (51, true, 40), (52, true, 20), (53, true, 20), (54, true, 8), (55, true, 40), (56, true, 40), (57, true, 40), (58, true, 20), (59, true, 20), (60, true, 40), (61, true, 12), (62, true, 28), (63, true, 40), (64, true, 20), (65, true, 20), (66, true, 8), (67, true, 40), (68, true, 40), (69, true, 40), (70, true, 20), (71, true, 20), (72, true, 8), (73, true, 40), (74, true, 40), (75, true, 40), (76, true, 20), (77, true, 8), (78, true, 20), (79, true, 8), (80, true, 40), (81, true, 8), (82, true, 7), (83, true, 80), (84, true, 80), (85, true, 80), (86, true, 30), (87, true, 60), (88, true, 60), (89, true, 180), (90, true, 80), (91, true, 80), (92, true, 40), (93, true, 20), (94, true, 20), (95, true, 10), (96, false, 168), (97, true, 60), (99, true, 128), (100, false, 356), (101, false, 208), (103, false, 384), (104, false, 80), (105, false, 20), (107, true, 160)])
    (bcert := [(102, false, 8), (108, false, 8), (116, false, 8), (356, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse50_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse50)
    (cert := [(12, true, 1), (14, true, 1), (15, true, 1), (89, true, 1), (105, false, 1), (106, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse50_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
