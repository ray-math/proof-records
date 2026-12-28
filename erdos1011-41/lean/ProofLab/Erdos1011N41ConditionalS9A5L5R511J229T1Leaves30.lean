import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse30
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse30)
    (cert := [(12, true, 1), (17, true, 1), (18, true, 1), (99, true, 1), (111, false, 1), (112, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse30_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse30)
    (cert := [(0, true, 144), (1, true, 68), (2, true, 90), (3, true, 68), (4, true, 68), (5, true, 8), (6, true, 46), (7, true, 8), (8, true, 46), (9, true, 90), (10, true, 90), (11, true, 8), (13, true, 90), (14, true, 90), (15, true, 28), (16, true, 18), (19, true, 90), (20, true, 8), (21, true, 288), (22, true, 46), (23, true, 8), (24, true, 46), (25, true, 8), (26, true, 42), (27, true, 4), (28, true, 90), (29, true, 34), (30, true, 8), (31, true, 46), (32, true, 34), (33, true, 68), (34, true, 48), (35, true, 68), (36, true, 8), (37, true, 34), (38, true, 68), (39, true, 68), (40, true, 30), (41, true, 42), (42, true, 30), (43, true, 46), (44, true, 460), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 46), (49, true, 46), (50, true, 46), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 46), (55, true, 10), (56, true, 36), (57, true, 46), (58, true, 34), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 46), (63, true, 46), (64, true, 46), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 46), (69, true, 18), (70, true, 28), (71, true, 46), (72, true, 22), (73, true, 12), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 46), (78, true, 46), (79, true, 46), (80, true, 34), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 46), (85, true, 46), (86, true, 46), (87, true, 34), (88, true, 34), (89, true, 8), (90, true, 46), (91, true, 34), (92, true, 11), (93, true, 144), (94, true, 144), (95, true, 144), (96, true, 144), (97, true, 144), (98, true, 144), (99, true, 54), (100, true, 144), (101, true, 144), (102, true, 90), (103, true, 46), (104, true, 8), (106, false, 48), (107, true, 90), (108, false, 288), (109, false, 460), (110, true, 180), (111, true, 180)])
    (bcert := [(102, false, 34), (108, false, 34), (116, false, 34), (356, false, 34)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse30_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
