import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2 : List Erdos1011Row :=
  [⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(940, (1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2_eq : erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 255 229 2) [1775, 1788, 1789, 1800, 1802, 1803, 1806, 1807, 1808, 1811, 1812, 1813, 1815, 1953, 1954, 1955, 1957, 2059, 2062, 2064, 2291, 2295, 2300, 2433, 2437, 2440, 2442, 2550, 2555, 2578, 2585, 2587] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 := by
  rw [erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
