import ProofLab.Erdos1011N41S8L5R125J37T2Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse24)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 36), (4, true, 40), (5, true, 36), (6, true, 40), (7, true, 40), (9, true, 4), (10, true, 4), (11, true, 10), (13, true, 4), (16, true, 40), (17, true, 40), (18, true, 50), (21, true, 90), (22, true, 40), (24, true, 10), (25, true, 4), (27, true, 16), (28, true, 28), (29, true, 40), (30, true, 28), (31, true, 16), (33, true, 10), (34, true, 10), (35, true, 10), (37, true, 30), (38, true, 20), (43, true, 4), (44, true, 8), (45, true, 36), (48, true, 8), (51, true, 8), (53, true, 14), (58, true, 4), (59, true, 3), (60, true, 13), (61, true, 60), (62, true, 40), (63, true, 40), (76, true, 90), (77, true, 80), (78, true, 36), (79, false, 50), (80, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse24)
    (cert := [(3, true, 102), (6, true, 131), (7, true, 102), (8, true, 18), (9, true, 74), (10, true, 74), (11, true, 29), (12, true, 17), (13, true, 74), (14, true, 28), (15, true, 28), (16, true, 131), (17, true, 102), (19, true, 160), (20, true, 160), (23, true, 46), (25, true, 74), (26, true, 57), (27, true, 80), (28, true, 57), (29, true, 74), (30, true, 57), (31, true, 80), (32, true, 57), (33, true, 46), (34, true, 46), (35, true, 46), (36, true, 56), (37, true, 102), (38, true, 8), (39, true, 27), (40, true, 2), (41, true, 29), (42, true, 606), (45, true, 194), (46, true, 28), (47, true, 17), (49, true, 160), (50, true, 28), (52, true, 177), (54, true, 120), (55, true, 29), (56, true, 29), (57, true, 14), (58, true, 46), (61, true, 143), (62, true, 131), (63, true, 102), (64, true, 58), (65, true, 29), (66, true, 29), (67, true, 29), (68, true, 29), (69, true, 29), (70, true, 29), (71, true, 29), (72, true, 29), (73, true, 29), (74, true, 29), (77, true, 233), (79, true, 320), (80, false, 680)])
    (bcert := [(1126, false, 29), (1134, false, 29), (1142, false, 29), (1158, false, 29), (1190, false, 29), (1222, false, 29), (1252, false, 29), (1253, false, 29), (1256, false, 29), (1260, false, 29), (1268, false, 29), (1272, false, 29), (1284, false, 29), (1285, false, 29), (1316, false, 29), (1317, false, 29), (1348, false, 29), (1349, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
