import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse52_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(677, (1 : Int)), (6, (-1 : Int)), (9, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(680, (1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse52_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse52_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [0, 3, 15, 36, 50, 64, 85, 449, 688, 761, 776, 793, 842, 933, 1008, 1031, 1042, 1043, 1046, 1047, 1230, 1238, 1250, 1317, 1386, 1402, 1419, 1468, 1562, 1635, 1657, 1673] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse52_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse52_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse52_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
