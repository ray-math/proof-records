import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse19_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse19_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse19_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [0, 15, 36, 64, 85, 86, 88, 133, 181, 211, 264, 449, 452, 544, 586, 593, 600, 643, 650, 657, 694, 727, 738, 749, 761, 776, 794, 808, 842, 878, 889, 900] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse19_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse19_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse19_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
