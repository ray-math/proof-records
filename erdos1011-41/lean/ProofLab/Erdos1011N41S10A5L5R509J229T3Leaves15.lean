import ProofLab.Erdos1011N41S10A5L5R509J229T3Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(1158, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1206, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(1158, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1206, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse15)
    (cert := [(0, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (20, false, 1), (34, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(1158, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1206, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(1158, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1206, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse15)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (5, true, 1), (20, false, 1), (33, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_subset r hr


end ProofLab.Erdos1011N41
