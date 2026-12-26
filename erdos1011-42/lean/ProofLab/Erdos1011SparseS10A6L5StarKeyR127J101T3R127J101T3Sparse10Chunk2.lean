import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse10_chunk2 : List Erdos1011Row :=
  [⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1353, (1 : Int)), (329, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse10_chunk2_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse10_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [2855, 2858, 2859, 4113] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse10_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse10_chunk2) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse10_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
