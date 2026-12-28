import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1594 : Erdos1011Row := ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1596 : Erdos1011Row := ⟨[(46, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1597 : Erdos1011Row := ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1600 : Erdos1011Row := ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1601 : Erdos1011Row := ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1603 : Erdos1011Row := ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1604 : Erdos1011Row := ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1605 : Erdos1011Row := ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1608 : Erdos1011Row := ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1611 : Erdos1011Row := ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1612 : Erdos1011Row := ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1617 : Erdos1011Row := ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk56 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1594,n41SharedS10A6L5StarR255J229T3Kind0Row1596,n41SharedS10A6L5StarR255J229T3Kind0Row1597,n41SharedS10A6L5StarR255J229T3Kind0Row1600,n41SharedS10A6L5StarR255J229T3Kind0Row1601,n41SharedS10A6L5StarR255J229T3Kind0Row1603,n41SharedS10A6L5StarR255J229T3Kind0Row1604,n41SharedS10A6L5StarR255J229T3Kind0Row1605,n41SharedS10A6L5StarR255J229T3Kind0Row1608,n41SharedS10A6L5StarR255J229T3Kind0Row1611,n41SharedS10A6L5StarR255J229T3Kind0Row1612,n41SharedS10A6L5StarR255J229T3Kind0Row1617]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk56_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk56 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1594, 1596, 1597, 1600, 1601, 1603, 1604, 1605, 1608, 1611, 1612, 1617] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk56, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk56_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1594_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1594 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1594_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1596_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1596 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1596_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1597_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1597 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1597_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1600_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1600 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1600_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1601_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1601 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1601_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1603_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1603 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1603_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1604_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1604 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1604_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1605_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1605 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1605_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1608_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1608 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1608_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1611_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1611 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1611_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1612_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1612 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1612_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1617_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1617 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1617_sub
end ProofLab.Erdos1011N41
