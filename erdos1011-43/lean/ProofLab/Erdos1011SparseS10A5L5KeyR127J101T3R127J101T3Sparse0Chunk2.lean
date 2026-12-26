import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2 : List Erdos1011Row :=
  [⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2_eq : erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 3) [656, 668, 679, 685, 692, 704, 710, 722, 732, 739, 751, 761, 771, 779, 786, 789, 803, 815, 816, 828, 836, 843, 854, 861, 871, 882, 889, 893, 912, 923, 930, 937] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
