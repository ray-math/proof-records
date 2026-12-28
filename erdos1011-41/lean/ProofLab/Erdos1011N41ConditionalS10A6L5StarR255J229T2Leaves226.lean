import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse226
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf452 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse226)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 35), (4, true, 30), (5, true, 5), (6, true, 15), (7, true, 15), (8, true, 15), (9, true, 6), (10, true, 35), (11, true, 35), (12, true, 35), (13, true, 5), (14, true, 35), (15, true, 35), (16, true, 35), (17, true, 30), (18, true, 15), (19, true, 35), (20, true, 15), (21, true, 15), (22, true, 30), (23, true, 35), (24, true, 30), (25, true, 30), (26, true, 23), (27, true, 35), (28, true, 6), (29, true, 15), (30, true, 15), (31, true, 15), (32, true, 15), (33, true, 15), (34, true, 15), (35, true, 30), (36, true, 20), (37, true, 20), (38, true, 5), (39, true, 30), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 9), (47, true, 30), (48, true, 35), (49, true, 35), (50, true, 35), (51, true, 35), (52, true, 35), (53, true, 35), (54, true, 30), (56, true, 30), (57, true, 53), (58, true, 35), (62, true, 65), (63, true, 30), (64, true, 35), (65, true, 215)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse226_subset r hr

end ProofLab.Erdos1011N41
