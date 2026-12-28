import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse32
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse32)
    (cert := [(1, true, 4), (2, true, 2), (3, true, 2), (6, true, 4), (7, true, 4), (8, true, 4), (10, true, 4), (12, true, 2), (13, true, 4), (14, true, 50), (18, true, 28), (19, true, 28), (22, true, 8), (23, true, 10), (24, true, 28), (25, true, 2), (44, true, 4), (45, true, 4), (47, true, 28), (49, true, 354), (52, true, 82), (55, true, 28), (56, true, 8), (57, true, 10), (59, true, 82), (62, true, 16), (63, true, 72), (65, true, 28), (66, true, 2), (67, true, 24), (69, true, 106), (72, true, 56), (81, true, 4), (82, true, 4), (83, true, 2), (84, true, 2), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 2), (94, true, 4), (95, true, 4), (100, true, 1), (101, true, 26), (109, true, 4), (112, true, 8), (119, false, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse32_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse32)
    (cert := [(0, true, 126), (4, true, 48), (5, true, 16), (6, true, 62), (9, true, 110), (10, true, 78), (11, true, 31), (13, true, 78), (15, true, 126), (16, true, 126), (17, true, 126), (18, true, 47), (19, true, 47), (20, true, 36), (21, true, 12), (23, true, 16), (24, true, 47), (25, true, 16), (26, true, 30), (27, true, 18), (28, true, 48), (29, true, 18), (30, true, 30), (31, true, 48), (32, true, 48), (33, true, 24), (34, true, 24), (35, true, 42), (36, true, 6), (37, true, 48), (38, true, 30), (39, true, 18), (40, true, 6), (41, true, 42), (42, true, 48), (43, true, 48), (44, true, 78), (45, true, 78), (46, true, 48), (47, true, 47), (48, true, 126), (50, true, 31), (51, true, 31), (52, true, 63), (53, true, 126), (54, true, 925), (58, true, 64), (60, true, 173), (61, true, 48), (64, true, 142), (65, true, 47), (66, true, 16), (68, true, 79), (69, true, 15), (70, true, 31), (71, true, 94), (73, true, 48), (74, true, 48), (75, true, 48), (76, true, 48), (77, true, 48), (78, true, 48), (79, true, 48), (80, true, 48), (85, true, 78), (96, true, 48), (97, true, 48), (98, true, 48), (99, true, 48), (100, true, 8), (101, true, 31), (102, true, 126), (103, true, 126), (104, true, 126), (105, true, 126), (106, true, 126), (107, true, 126), (108, true, 126), (109, true, 78), (110, true, 48), (112, true, 156), (115, true, 48), (116, true, 126), (117, true, 126), (120, false, 972)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse32_subset r hr

end ProofLab.Erdos1011N41
