import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse23
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse23)
    (cert := [(0, true, 20), (2, true, 12), (3, true, 12), (4, true, 20), (8, true, 8), (9, true, 8), (12, true, 4), (14, true, 20), (15, true, 20), (19, true, 4), (23, true, 24), (24, true, 20), (27, true, 10), (29, true, 4), (32, true, 4), (33, true, 12), (34, true, 8), (35, true, 20), (36, true, 8), (37, true, 12), (38, true, 20), (39, true, 12), (47, true, 20), (51, true, 4), (60, true, 4), (66, true, 4), (74, true, 4), (77, true, 4), (82, true, 4), (83, true, 1), (84, true, 20), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (90, true, 24), (91, true, 20), (92, true, 10), (93, true, 20), (95, true, 10), (97, false, 12), (98, false, 20), (100, false, 4), (102, false, 4), (104, true, 40), (105, true, 44), (106, true, 12), (107, true, 20)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse23)
    (cert := [(0, true, 146), (1, true, 140), (2, true, 140), (4, true, 98), (5, true, 56), (6, true, 586), (7, true, 98), (8, true, 56), (9, true, 56), (10, true, 98), (11, true, 98), (13, true, 488), (16, true, 98), (17, true, 98), (18, true, 714), (19, true, 926), (20, true, 98), (21, true, 616), (22, true, 98), (25, true, 98), (26, true, 50), (28, true, 2), (29, true, 26), (30, true, 6), (31, true, 104), (32, true, 28), (33, true, 240), (34, true, 56), (35, true, 452), (36, true, 56), (37, true, 84), (38, true, 56), (39, true, 42), (40, true, 42), (41, true, 98), (42, true, 984), (43, true, 98), (44, true, 98), (45, true, 98), (46, true, 98), (48, true, 98), (49, true, 98), (50, true, 28), (52, true, 6), (53, true, 6), (54, true, 98), (55, true, 104), (56, true, 104), (57, true, 98), (58, true, 98), (59, true, 98), (60, true, 28), (61, true, 6), (62, true, 6), (63, true, 98), (64, true, 104), (65, true, 104), (66, true, 28), (67, true, 6), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 98), (72, true, 104), (73, true, 104), (75, true, 28), (76, true, 6), (78, true, 28), (79, true, 6), (80, true, 104), (81, true, 3), (82, true, 22), (84, true, 196), (85, true, 196), (86, true, 196), (87, true, 196), (88, true, 196), (89, true, 196), (90, true, 684), (91, true, 812), (92, true, 196), (93, true, 98), (94, true, 98), (96, true, 48), (97, false, 240), (98, false, 452), (99, true, 714), (100, false, 926), (101, false, 984), (103, true, 98), (104, false, 488), (106, false, 616)])
    (bcert := [(102, false, 28), (108, false, 28), (116, false, 28), (356, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
