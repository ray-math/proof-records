import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk0_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [0, 8, 36, 49, 64, 86, 182, 201, 212, 226, 241, 244, 255, 265, 346, 353, 360, 486, 497, 508, 585, 592, 599, 725, 736, 747, 762, 776, 794, 876, 887, 898] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
