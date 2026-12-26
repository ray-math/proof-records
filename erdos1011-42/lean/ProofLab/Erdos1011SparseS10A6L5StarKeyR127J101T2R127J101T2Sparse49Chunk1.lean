import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1 : List Erdos1011Row :=
  [⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [571, 581, 590, 636, 642, 649, 656, 671, 688, 696, 703, 718, 726, 737, 748, 761, 775, 794, 843, 854, 869, 884, 938, 960, 970, 981, 992, 1008, 1017, 1031, 1046, 1050] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
