import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse24
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse24)
    (cert := [(0, true, 255), (2, true, 156), (4, true, 156), (7, true, 255), (8, true, 48), (10, true, 156), (11, true, 156), (12, true, 156), (13, true, 39), (14, true, 104), (15, true, 104), (17, true, 52), (18, true, 104), (20, true, 52), (21, true, 60), (22, true, 60), (23, true, 60), (24, true, 60), (25, true, 24), (26, true, 36), (27, true, 60), (28, true, 60), (29, true, 48), (30, true, 12), (31, true, 12), (32, true, 48), (33, true, 156), (36, true, 60), (37, true, 60), (38, true, 36), (39, true, 24), (40, true, 60), (41, true, 104), (42, true, 112), (43, true, 112), (44, true, 36), (45, true, 104), (46, true, 52), (48, true, 156), (49, true, 195), (52, true, 148), (53, true, 112), (54, true, 164), (56, true, 12), (57, true, 32), (58, true, 1864), (61, true, 52), (62, true, 60), (63, true, 260), (65, true, 208), (66, true, 60), (67, true, 60), (68, true, 60), (69, true, 156), (70, true, 60), (71, true, 60), (72, true, 60), (73, true, 60), (74, true, 60), (75, true, 60), (76, true, 60), (77, true, 60), (78, true, 78), (79, true, 78), (80, true, 60), (81, true, 60), (82, true, 60), (83, true, 60), (84, true, 60), (85, true, 60), (86, true, 60), (87, true, 60), (88, true, 117), (89, true, 39), (91, true, 156), (93, true, 156), (95, true, 39), (97, true, 117), (98, true, 60), (99, true, 60), (100, true, 60), (101, true, 60), (102, true, 60), (103, true, 26), (104, true, 52), (105, true, 255), (106, true, 255), (107, true, 99), (108, true, 255), (109, true, 255), (110, true, 255), (111, true, 255), (112, true, 255), (113, true, 60), (120, true, 351), (121, false, 1968)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse24)
    (cert := [(0, true, 5), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 1), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 1), (14, true, 4), (15, true, 4), (16, true, 4), (18, true, 4), (19, true, 4), (34, true, 4), (35, true, 4), (41, true, 4), (43, true, 8), (45, true, 4), (47, true, 4), (48, true, 4), (49, true, 5), (50, true, 2), (51, true, 2), (52, true, 6), (53, true, 2), (55, true, 8), (59, true, 16), (60, true, 20), (63, true, 8), (64, true, 8), (69, true, 4), (78, true, 4), (88, true, 1), (90, true, 3), (92, true, 4), (93, true, 2), (94, true, 2), (95, true, 3), (96, true, 1), (103, true, 2), (105, true, 1), (106, true, 5), (107, true, 5), (108, true, 1), (109, true, 5), (110, true, 5), (111, true, 1), (112, true, 9), (116, false, 4), (120, true, 9), (121, true, 12), (122, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse24_subset r hr

end ProofLab.Erdos1011N41
