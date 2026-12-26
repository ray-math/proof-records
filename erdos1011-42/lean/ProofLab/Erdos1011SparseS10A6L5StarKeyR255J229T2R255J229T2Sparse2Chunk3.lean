import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R255J229t2_sparse2_chunk3 : List Erdos1011Row :=
  [⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R255J229t2_sparse2_chunk3_eq : erdos1011LP_s10a6l5star_R255J229t2_sparse2_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 255 229 2) [1810, 1814, 1854, 1867, 1869, 1896, 1897, 1903, 1945, 1961, 1963, 1990, 1997, 2021, 2043, 2055, 2059, 2062, 2064, 2079, 2082, 2123, 2132, 2187, 2197, 2199, 2226, 2263, 2285, 2291, 2298, 2301] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R255J229t2_sparse2_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R255J229t2_sparse2_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 := by
  rw [erdos1011LP_s10a6l5star_R255J229t2_sparse2_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
