import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1 : List Erdos1011Row :=
  [⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1_eq : erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 2) [853, 923, 935, 942, 947, 1013, 1018, 1019, 1022, 1041, 1044, 1071, 1075, 1080, 1085, 1094, 1101, 1114, 1121, 1125, 1132, 1135, 1143, 1146, 1157, 1158, 1170, 1177, 1182, 1189, 1196, 1200] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
