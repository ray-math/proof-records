import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 15/5052 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R255J101t2_sparse1 : List Erdos1011Row :=
  [⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R255J101t2_sparse1_eq : erdos1011LP_s10a5l5_R255J101t2_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 255 101 2) [1122, 1179, 1197, 1804, 1806, 1808, 1833, 1835, 1837, 1855, 1857, 1859, 1902, 1905, 1908] := by
  decide +kernel
