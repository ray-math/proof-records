import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse39_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(680, (1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(708, (1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse39_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse39_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [0, 1, 3, 4, 37, 42, 69, 85, 86, 135, 136, 137, 452, 454, 693, 761, 775, 794, 838, 844, 933, 935, 1011, 1031, 1042, 1046, 1047, 1232, 1233, 1238, 1285, 1317] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse39_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse39_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse39_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
