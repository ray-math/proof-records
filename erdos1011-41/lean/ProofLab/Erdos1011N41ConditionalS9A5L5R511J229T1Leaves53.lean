import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse53
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf106 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse53)
    (cert := [(0, true, 34), (1, true, 30), (2, true, 34), (3, true, 34), (4, true, 30), (5, true, 30), (6, true, 26), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 2), (14, true, 2), (15, true, 4), (16, true, 30), (18, true, 4), (19, true, 4), (20, true, 4), (22, true, 4), (23, true, 4), (25, true, 4), (26, true, 30), (28, true, 4), (31, true, 4), (32, true, 48), (33, true, 34), (34, true, 8), (35, true, 34), (36, true, 34), (37, true, 38), (38, true, 62), (40, true, 4), (42, true, 8), (43, true, 8), (45, true, 8), (46, true, 4), (47, true, 4), (48, true, 8), (50, true, 8), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 8), (58, true, 8), (60, true, 8), (62, true, 4), (63, true, 4), (65, true, 8), (66, true, 8), (69, true, 8), (70, true, 4), (71, true, 4), (73, true, 8), (75, true, 8), (77, true, 8), (78, true, 4), (79, true, 4), (81, true, 2), (82, true, 6), (84, true, 8), (87, true, 8), (88, true, 4), (89, true, 4), (91, true, 8), (92, true, 15), (93, true, 38), (94, true, 38), (95, true, 38), (96, true, 4), (97, true, 34), (98, true, 34), (99, true, 38), (100, true, 38), (101, true, 38), (102, true, 30), (103, true, 4), (104, true, 4), (106, false, 48), (107, true, 34), (109, true, 106), (110, false, 62), (111, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse53_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf107 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse53)
    (cert := [(0, true, 100), (1, true, 12), (2, true, 76), (3, true, 76), (4, true, 64), (5, true, 76), (6, true, 76), (7, true, 64), (8, true, 24), (10, true, 24), (12, true, 12), (13, true, 16), (14, true, 8), (17, true, 340), (18, true, 24), (21, true, 24), (24, true, 24), (27, true, 70), (29, true, 16), (30, true, 8), (33, true, 76), (34, true, 24), (35, true, 100), (36, true, 100), (37, true, 100), (39, true, 76), (41, true, 24), (43, true, 24), (44, true, 24), (48, true, 24), (49, true, 20), (50, true, 4), (51, true, 24), (56, true, 24), (57, true, 24), (59, true, 8), (61, true, 16), (64, true, 24), (67, true, 24), (68, true, 24), (72, true, 24), (74, true, 24), (76, true, 24), (80, true, 24), (83, true, 8), (85, true, 16), (86, true, 24), (90, true, 24), (92, true, 35), (93, true, 100), (94, true, 100), (95, true, 100), (96, true, 100), (97, true, 100), (98, true, 100), (99, true, 42), (100, true, 100), (101, true, 100), (102, true, 76), (103, true, 24), (105, true, 6), (107, true, 76), (109, true, 300), (110, true, 76), (111, false, 340), (112, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse53_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
