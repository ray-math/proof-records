import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse76
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf152 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse76)
    (cert := [(0, true, 235), (2, true, 120), (7, true, 235), (9, true, 120), (11, true, 120), (14, true, 120), (15, true, 120), (16, true, 90), (17, true, 120), (18, true, 120), (19, true, 120), (20, true, 120), (21, true, 120), (22, true, 25), (23, true, 25), (24, true, 25), (25, true, 25), (26, true, 25), (27, true, 25), (28, true, 25), (29, true, 25), (30, true, 25), (31, true, 120), (32, true, 120), (33, true, 120), (34, true, 25), (35, true, 20), (36, true, 5), (37, true, 25), (38, true, 25), (39, true, 210), (41, true, 120), (43, true, 240), (44, true, 120), (45, true, 120), (48, true, 139), (50, true, 101), (51, true, 114), (52, true, 139), (53, true, 19), (54, true, 139), (55, true, 19), (56, true, 38), (57, true, 1070), (60, true, 120), (61, true, 25), (63, true, 240), (65, true, 240), (66, true, 25), (67, true, 25), (68, true, 25), (69, true, 120), (70, true, 25), (71, true, 25), (72, true, 25), (73, true, 25), (74, true, 25), (75, true, 25), (76, true, 25), (77, true, 25), (78, true, 120), (79, true, 25), (80, true, 25), (81, true, 25), (82, true, 25), (83, true, 10), (84, true, 15), (85, true, 25), (86, true, 20), (87, true, 5), (88, true, 25), (89, true, 30), (90, true, 90), (91, true, 120), (92, true, 90), (93, true, 30), (94, true, 90), (95, true, 30), (96, true, 25), (97, true, 20), (98, true, 5), (99, true, 25), (100, true, 25), (101, true, 25), (102, true, 60), (104, true, 235), (105, true, 235), (106, true, 115), (107, true, 235), (108, true, 235), (109, true, 235), (110, true, 235), (111, true, 235), (112, true, 25), (113, true, 240), (114, true, 210), (115, false, 1190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse76_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf153 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse76)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (39, true, 2), (40, true, 22), (42, true, 4), (44, true, 2), (46, true, 2), (47, true, 3), (48, true, 3), (49, true, 1), (50, true, 3), (54, true, 4), (58, true, 2), (59, true, 2), (62, true, 4), (64, true, 4), (103, true, 1), (105, true, 2), (106, true, 2), (108, true, 2), (109, true, 2), (111, true, 2), (114, true, 2), (116, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse76_subset r hr

end ProofLab.Erdos1011N41
