import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse13_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse13_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse13_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [0, 18, 20, 36, 39, 49, 64, 67, 68, 85, 86, 133, 455, 694, 761, 775, 793, 838, 938, 1013, 1036, 1051, 1052, 1183, 1184, 1210, 1228, 1320, 1386, 1387, 1401, 1402] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse13_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse13_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse13_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
