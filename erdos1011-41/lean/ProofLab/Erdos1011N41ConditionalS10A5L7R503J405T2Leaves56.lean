import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse56
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse56)
    (cert := [(23, true, 1), (26, true, 1), (27, true, 1), (94, true, 1), (97, false, 1), (98, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse56_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf113 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse56)
    (cert := [(0, true, 104), (1, true, 80), (2, true, 80), (3, true, 80), (4, true, 104), (5, true, 80), (6, true, 80), (7, true, 168), (8, true, 124), (9, true, 124), (10, true, 124), (11, true, 24), (12, true, 24), (13, true, 24), (14, true, 24), (15, true, 24), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 24), (20, true, 104), (21, true, 40), (22, true, 104), (24, true, 80), (25, true, 80), (28, true, 24), (29, true, 24), (30, true, 8), (31, true, 16), (32, true, 8), (33, true, 16), (34, true, 124), (35, true, 560), (36, true, 50), (37, true, 322), (38, true, 232), (39, true, 124), (40, true, 27), (41, true, 77), (42, true, 245), (43, true, 77), (44, true, 70), (45, true, 174), (46, true, 144), (47, true, 124), (48, true, 416), (49, true, 24), (50, true, 44), (51, true, 416), (52, true, 248), (53, true, 24), (54, true, 24), (55, true, 24), (56, true, 800), (57, true, 248), (58, true, 24), (59, true, 24), (60, true, 24), (61, true, 24), (62, true, 24), (63, true, 24), (64, true, 24), (65, true, 24), (66, true, 80), (67, true, 168), (68, true, 24), (69, true, 24), (70, true, 24), (71, true, 16), (72, true, 8), (73, true, 24), (74, true, 24), (75, true, 24), (76, true, 24), (77, true, 248), (78, true, 80), (79, true, 168), (80, true, 248), (81, true, 248), (82, true, 24), (83, true, 24), (84, true, 24), (85, true, 24), (86, true, 24), (87, true, 124), (88, true, 24), (89, true, 104), (90, true, 104), (91, true, 104), (92, true, 64), (93, true, 104), (95, true, 80), (96, true, 24), (97, true, 160), (99, false, 560), (100, false, 232), (101, false, 800), (102, false, 416)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse56_subset r hr

end ProofLab.Erdos1011N41
