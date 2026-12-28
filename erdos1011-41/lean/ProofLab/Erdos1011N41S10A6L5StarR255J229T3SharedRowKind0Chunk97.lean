import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2589 : Erdos1011Row := ⟨[(89, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2591 : Erdos1011Row := ⟨[(35, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2592 : Erdos1011Row := ⟨[(36, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2593 : Erdos1011Row := ⟨[(37, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2598 : Erdos1011Row := ⟨[(58, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2599 : Erdos1011Row := ⟨[(59, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2601 : Erdos1011Row := ⟨[(68, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2602 : Erdos1011Row := ⟨[(69, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2603 : Erdos1011Row := ⟨[(78, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2607 : Erdos1011Row := ⟨[(45, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2608 : Erdos1011Row := ⟨[(46, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2609 : Erdos1011Row := ⟨[(47, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk97 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2589,n41SharedS10A6L5StarR255J229T3Kind0Row2591,n41SharedS10A6L5StarR255J229T3Kind0Row2592,n41SharedS10A6L5StarR255J229T3Kind0Row2593,n41SharedS10A6L5StarR255J229T3Kind0Row2598,n41SharedS10A6L5StarR255J229T3Kind0Row2599,n41SharedS10A6L5StarR255J229T3Kind0Row2601,n41SharedS10A6L5StarR255J229T3Kind0Row2602,n41SharedS10A6L5StarR255J229T3Kind0Row2603,n41SharedS10A6L5StarR255J229T3Kind0Row2607,n41SharedS10A6L5StarR255J229T3Kind0Row2608,n41SharedS10A6L5StarR255J229T3Kind0Row2609]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk97_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk97 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2589, 2591, 2592, 2593, 2598, 2599, 2601, 2602, 2603, 2607, 2608, 2609] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk97, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk97_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2589_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2589 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2589_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2591_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2591 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2591_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2592_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2592 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2592_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2593_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2593 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2593_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2598_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2598 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2598_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2599_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2599 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2599_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2601_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2601 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2601_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2602_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2602 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2602_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2603_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2603 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2603_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2607_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2607 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2607_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2608_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2608 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2608_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2609_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2609 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2609_sub
end ProofLab.Erdos1011N41
