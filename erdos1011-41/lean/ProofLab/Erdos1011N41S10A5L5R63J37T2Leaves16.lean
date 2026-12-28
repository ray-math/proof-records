import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse16)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 30), (4, true, 38), (5, true, 156), (7, true, 38), (9, true, 38), (10, true, 38), (11, true, 38), (13, true, 38), (15, true, 8), (16, true, 8), (17, true, 6), (19, true, 2), (20, true, 12), (21, true, 4), (22, true, 8), (24, true, 16), (27, true, 16), (29, true, 8), (31, true, 8), (32, true, 118), (34, true, 38), (35, true, 46), (36, true, 38), (37, true, 38), (38, true, 38), (39, true, 8), (41, true, 46), (42, true, 38), (43, true, 156), (44, true, 8), (46, true, 8), (47, true, 16), (48, true, 8), (50, true, 16), (52, true, 6), (53, true, 10), (55, true, 6), (56, true, 2), (58, true, 8), (60, true, 8), (61, true, 16), (62, true, 8), (64, true, 16), (66, true, 16), (68, true, 8), (70, true, 8), (73, true, 8), (74, true, 6), (75, true, 2), (76, true, 8), (78, true, 16), (81, true, 16), (82, true, 2), (83, true, 6), (85, true, 8), (86, true, 8), (87, true, 18), (88, true, 36), (89, true, 8), (90, true, 6), (91, true, 48), (95, true, 32), (96, true, 22), (98, true, 8), (99, true, 8), (101, true, 11), (102, true, 38), (103, true, 38), (104, true, 38), (105, true, 38), (106, true, 46), (107, true, 38), (108, true, 38), (109, true, 46), (110, false, 8), (111, true, 38), (112, true, 194), (113, false, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse16)
    (cert := [(0, true, 220), (2, true, 220), (3, true, 220), (6, true, 220), (8, true, 220), (9, true, 220), (10, true, 220), (11, true, 220), (12, true, 220), (14, true, 100), (16, true, 100), (18, true, 100), (20, true, 44), (23, true, 100), (25, true, 44), (26, true, 44), (28, true, 20), (29, true, 80), (30, true, 100), (33, true, 220), (34, true, 220), (35, true, 1220), (36, true, 220), (37, true, 220), (38, true, 220), (40, true, 100), (41, true, 1220), (42, true, 220), (43, true, 220), (44, true, 1000), (45, true, 100), (47, true, 44), (49, true, 100), (51, true, 44), (52, true, 44), (54, true, 100), (57, true, 100), (59, true, 100), (61, true, 44), (63, true, 100), (65, true, 44), (66, true, 44), (67, true, 20), (69, true, 80), (71, true, 60), (72, true, 40), (74, true, 44), (77, true, 100), (79, true, 44), (80, true, 44), (82, true, 100), (84, true, 100), (86, true, 100), (87, true, 88), (88, true, 176), (89, true, 100), (92, true, 88), (93, true, 44), (94, true, 132), (95, true, 132), (96, true, 132), (97, true, 40), (98, true, 60), (99, true, 22), (100, true, 39), (101, true, 49), (102, true, 220), (103, true, 220), (104, true, 220), (105, true, 220), (106, true, 1220), (107, true, 220), (108, true, 220), (109, true, 1220), (110, false, 1000), (111, true, 220), (112, true, 440), (113, true, 220)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
