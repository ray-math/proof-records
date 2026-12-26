import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3 : List Erdos1011Row :=
  [⟨[(48, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3_eq : erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 2) [910, 970, 981, 982, 992, 993, 1003, 1004, 1062, 1063, 1071, 1075, 1089, 1090, 1094, 1095, 1096, 1101, 1102, 1120, 1139, 1146, 1177, 1192, 1203, 1222, 1224, 1227, 1231, 1236, 1244, 1247] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 := by
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
