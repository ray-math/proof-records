import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse97_chunk3 : List Erdos1011Row :=
  [⟨[(14, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse97_chunk3_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse97_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [1509, 1562, 1574, 1638, 1644, 1660, 1673, 1681, 1692, 1710, 1737, 1774, 1789, 1792, 1807, 1835, 1855, 1860, 1867, 1879, 1896, 1949, 1961, 2025, 2031, 2044, 2060, 2068, 2079, 2097, 2124, 2154] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse97_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse97_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse97_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
