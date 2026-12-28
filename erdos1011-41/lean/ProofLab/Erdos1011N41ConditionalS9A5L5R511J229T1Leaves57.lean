import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse57
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf114 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse57)
    (cert := [(0, true, 12), (1, true, 16), (2, true, 10), (3, true, 16), (4, true, 12), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 2), (10, true, 6), (11, true, 50), (12, true, 6), (15, true, 50), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 60), (20, true, 10), (21, true, 4), (22, true, 2), (23, true, 6), (24, true, 6), (25, true, 10), (26, true, 6), (27, true, 6), (28, true, 10), (29, true, 30), (30, true, 6), (31, true, 16), (32, true, 22), (33, true, 16), (34, true, 6), (35, true, 110), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 4), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 2), (61, true, 4), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 5), (78, true, 22), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (83, true, 22), (84, true, 74), (85, true, 22), (86, true, 22), (87, true, 10), (88, true, 6), (89, true, 6), (90, true, 10), (92, true, 54), (93, false, 30), (94, false, 50), (95, false, 110), (96, false, 2), (97, false, 50), (99, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse57_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf115 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse57)
    (cert := [(11, true, 1), (13, true, 1), (14, true, 1), (84, true, 1), (97, false, 1), (98, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse57_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
