import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [0, 7, 36, 50, 64, 85, 136, 137, 175, 181, 213, 217, 225, 252, 259, 266, 273, 351, 417, 452, 487, 498, 509, 590, 656, 691, 693, 726, 737, 748, 761, 777] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
