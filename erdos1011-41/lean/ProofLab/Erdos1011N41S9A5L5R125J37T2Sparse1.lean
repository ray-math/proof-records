import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/2197 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l5_R125J37t2_sparse1 : List Erdos1011Row :=
  [⟨[(390, (1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (58, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l5_R125J37t2_sparse1_eq : erdos1011LP_n41_s9a5l5_R125J37t2_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 9 5 5 55 16 0 125 37 2) [500, 539, 540, 543, 771, 773, 775] := by
  decide +kernel

end ProofLab.Erdos1011N41
