import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t2_sparse44_chunk2 : List Erdos1011Row :=
  [⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t2_sparse44_chunk2_eq : erdos1011LP_s10a5l5_R127J101t2_sparse44_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 2) [2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t2_sparse44_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse44_chunk2) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse44_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
