import ProofLab.Erdos1011N41S9A4L5R63J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse0)
    (cert := [(0, true, 16), (1, true, 8), (2, true, 8), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 2), (13, true, 8), (14, true, 8), (16, true, 18), (17, true, 52), (18, true, 18), (19, true, 8), (21, true, 8), (22, true, 64), (25, true, 8), (27, true, 16), (28, true, 2), (30, true, 8), (31, true, 18), (33, true, 4), (34, true, 14), (35, true, 8), (37, true, 8), (39, true, 16), (40, true, 2), (42, true, 8), (43, true, 18), (44, true, 16), (45, true, 2), (47, true, 8), (48, true, 8), (51, true, 8), (53, true, 8), (54, true, 14), (55, true, 14), (57, true, 8), (58, true, 10), (59, true, 26), (60, true, 12), (61, true, 24), (63, true, 8), (64, true, 8), (65, true, 1), (66, true, 16), (67, true, 16), (68, true, 16), (70, false, 8), (73, false, 70), (75, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse0)
    (cert := [(0, true, 416), (1, true, 160), (2, true, 64), (3, true, 192), (4, true, 416), (6, true, 416), (7, true, 416), (8, true, 416), (9, true, 288), (11, true, 416), (12, true, 70), (13, true, 128), (14, true, 128), (15, true, 136), (16, true, 350), (17, true, 1116), (18, true, 486), (19, true, 96), (20, true, 32), (21, true, 128), (23, true, 416), (24, true, 96), (26, true, 32), (27, true, 416), (28, true, 70), (29, true, 128), (31, true, 262), (32, true, 224), (33, true, 140), (34, true, 346), (36, true, 128), (38, true, 128), (39, true, 280), (40, true, 206), (41, true, 128), (43, true, 486), (44, true, 416), (45, true, 70), (46, true, 128), (49, true, 128), (50, true, 128), (52, true, 416), (54, true, 346), (55, true, 210), (56, true, 128), (58, true, 278), (59, true, 694), (60, true, 276), (61, true, 696), (62, true, 128), (64, true, 128), (65, true, 115), (66, true, 416), (67, true, 416), (68, true, 416), (70, false, 128), (73, false, 1602), (75, true, 416)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
