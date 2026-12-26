import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t4_sparse0_chunk4 : List Erdos1011Row :=
  [⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t4_sparse0_chunk4_eq : erdos1011LP_s10a5l5_R127J101t4_sparse0_chunk4 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 4) [3693, 3724] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t4_sparse0_chunk4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t4_sparse0_chunk4) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 := by
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse0_chunk4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
