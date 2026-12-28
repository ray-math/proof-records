import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse62
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf124 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse62)
    (cert := [(0, true, 36), (1, true, 26), (2, true, 10), (3, true, 26), (4, true, 36), (5, true, 26), (6, true, 26), (9, true, 10), (11, true, 10), (13, true, 10), (14, true, 26), (15, true, 26), (17, true, 10), (20, true, 6), (21, true, 4), (24, true, 8), (25, true, 2), (27, true, 26), (29, true, 10), (30, true, 26), (31, true, 70), (33, true, 26), (34, true, 36), (35, true, 26), (36, true, 10), (37, true, 54), (42, true, 10), (43, true, 10), (44, true, 10), (49, true, 10), (50, true, 8), (51, true, 2), (52, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (76, true, 4), (77, true, 6), (78, true, 10), (79, true, 10), (81, true, 10), (82, true, 13), (83, true, 36), (84, true, 36), (85, true, 36), (86, true, 36), (87, true, 36), (88, true, 36), (89, true, 36), (90, true, 36), (91, true, 10), (92, true, 26), (93, true, 10), (95, true, 26), (97, true, 88), (98, false, 70), (99, true, 26), (104, false, 54), (105, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse62_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf125 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse62)
    (cert := [(0, true, 6), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 6), (10, true, 6), (12, true, 6), (15, true, 6), (16, true, 6), (18, true, 6), (19, true, 6), (22, true, 2), (23, true, 4), (26, true, 26), (28, true, 6), (30, true, 26), (32, true, 6), (33, true, 32), (34, true, 32), (35, true, 32), (38, true, 26), (39, true, 6), (40, true, 6), (41, true, 6), (45, true, 6), (46, true, 4), (47, true, 2), (48, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (65, true, 6), (66, true, 6), (67, true, 2), (68, true, 4), (72, true, 6), (73, true, 4), (74, true, 2), (75, true, 6), (80, true, 6), (82, true, 13), (83, true, 32), (84, true, 32), (85, true, 32), (86, true, 32), (87, true, 32), (88, true, 32), (89, true, 32), (90, true, 38), (91, true, 32), (92, true, 26), (94, true, 6), (95, true, 26), (97, true, 96), (99, true, 6), (103, false, 6), (104, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse62_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
