import ProofLab.Erdos1011N41S10A6L5StarR511J485T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse4)
    (cert := [(0, true, 206), (1, true, 206), (2, true, 98), (3, true, 396), (4, true, 396), (8, true, 206), (9, true, 206), (10, true, 206), (12, true, 116), (14, true, 106), (15, true, 2), (18, true, 100), (19, true, 2), (21, true, 98), (22, true, 108), (25, true, 404), (26, true, 404), (27, true, 891), (28, true, 701), (29, true, 99), (30, true, 693), (31, true, 404), (32, true, 198), (33, true, 8), (34, true, 792), (38, true, 98), (39, true, 18), (40, true, 108), (42, true, 100), (44, true, 100), (46, true, 80), (47, true, 28), (48, true, 116), (51, true, 98), (52, true, 10), (54, true, 100), (56, true, 100), (58, true, 90), (61, true, 18), (62, true, 116), (65, true, 88), (66, true, 20), (67, true, 6), (69, true, 94), (70, true, 100), (72, true, 108), (73, true, 46), (76, true, 70), (77, true, 2), (78, true, 106), (81, true, 4), (82, true, 6), (83, true, 90), (84, true, 100), (86, true, 108), (88, true, 44), (90, true, 72), (91, true, 108), (93, true, 116), (94, true, 108), (97, true, 108), (98, true, 5), (99, true, 90), (100, true, 8), (101, true, 206), (102, true, 206), (103, true, 206), (104, true, 206), (105, true, 206), (106, true, 206), (107, true, 206), (108, true, 206), (109, true, 206), (110, true, 206), (111, true, 206), (112, true, 206), (113, true, 90), (114, true, 206), (115, true, 206), (117, true, 618)])
    (bcert := [(102, false, 198), (108, false, 198), (116, false, 198)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse4)
    (cert := [(0, true, 246), (1, true, 246), (2, true, 246), (3, true, 416), (4, true, 416), (5, true, 246), (6, true, 246), (7, true, 246), (11, true, 162), (13, true, 124), (16, true, 74), (17, true, 12), (19, true, 24), (20, true, 62), (23, true, 4), (24, true, 120), (25, true, 454), (26, true, 454), (27, true, 208), (28, true, 38), (29, true, 832), (31, true, 454), (32, true, 936), (33, true, 766), (34, true, 104), (35, true, 728), (36, true, 122), (37, true, 40), (41, true, 124), (42, true, 86), (43, true, 86), (45, true, 124), (49, true, 120), (50, true, 42), (51, true, 122), (53, true, 2), (54, true, 50), (55, true, 36), (57, true, 86), (59, true, 122), (60, true, 2), (63, true, 162), (64, true, 124), (68, true, 86), (70, true, 86), (71, true, 124), (74, true, 86), (75, true, 76), (79, true, 46), (80, true, 78), (81, true, 86), (84, true, 86), (85, true, 118), (87, true, 6), (89, true, 84), (90, true, 78), (91, true, 124), (92, true, 162), (95, true, 124), (96, true, 124), (98, true, 1), (99, true, 84), (100, true, 38), (101, true, 246), (102, true, 246), (103, true, 246), (104, true, 246), (105, true, 246), (106, true, 246), (107, true, 246), (108, true, 246), (109, true, 246), (110, true, 246), (111, true, 84), (112, true, 246), (113, true, 246), (114, true, 246), (115, true, 246), (116, true, 738)])
    (bcert := [(102, false, 208), (108, false, 208), (116, false, 208)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
