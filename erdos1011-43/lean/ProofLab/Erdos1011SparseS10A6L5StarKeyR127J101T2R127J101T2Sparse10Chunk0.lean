import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse10_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse10_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse10_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [0, 15, 36, 64, 85, 86, 87, 133, 181, 212, 262, 305, 347, 354, 361, 404, 411, 418, 449, 452, 488, 499, 510, 688, 691, 760, 776, 793, 807, 841, 877, 888] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse10_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse10_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse10_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
