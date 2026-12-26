import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse52_chunk2 : List Erdos1011Row :=
  [⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse52_chunk2_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse52_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [963, 977, 1014, 1018, 1031, 1046, 1047, 1055, 1071, 1087, 1111, 1154, 1178, 1181, 1192, 1200, 1207, 1211, 1212, 1215, 1232, 1233, 1235, 1249, 1254, 1257, 1264, 1272, 1297, 1317, 1322, 1329] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse52_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse52_chunk2) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse52_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
