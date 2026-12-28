import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2 : List Erdos1011Row :=
  [⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2_eq : erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 9 5 71 21 0 223 85 2) [314, 320, 365, 408, 416, 417, 425, 432, 468, 497, 511, 516] := by
  decide +kernel

theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2) :
    r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 2 := by
  rw [erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
