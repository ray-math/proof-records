import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1 : List Erdos1011Row :=
  [⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(549, (1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1_eq : erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 255 229 2) [488, 506, 528, 536, 546, 698, 701, 703, 704, 849, 852, 855, 918, 921, 923, 924, 935, 937, 938, 943, 946, 948, 949, 1019, 1022, 1041, 1044, 1046, 1071, 1072, 1074, 1075] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 := by
  rw [erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
