import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8 : List Erdos1011Row :=
  [⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8_eq : erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 4) [1747, 1754, 1760, 1776, 1779, 1783, 1788, 1796, 1801, 1804, 1808, 1811, 1814, 1823, 1830, 1837, 1840, 1848, 1859, 1872, 1877, 1880, 1888, 1894, 1897, 1899, 1908, 1910, 1921, 1935, 1936, 1937] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 := by
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
