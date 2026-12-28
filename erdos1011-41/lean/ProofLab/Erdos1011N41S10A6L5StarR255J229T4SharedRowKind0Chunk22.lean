import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row859 : Erdos1011Row := ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row866 : Erdos1011Row := ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row867 : Erdos1011Row := ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row869 : Erdos1011Row := ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row870 : Erdos1011Row := ⟨[(37, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row876 : Erdos1011Row := ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row877 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row880 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row881 : Erdos1011Row := ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row883 : Erdos1011Row := ⟨[(14, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row884 : Erdos1011Row := ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row885 : Erdos1011Row := ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk22 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row859,n41SharedS10A6L5StarR255J229T4Kind0Row866,n41SharedS10A6L5StarR255J229T4Kind0Row867,n41SharedS10A6L5StarR255J229T4Kind0Row869,n41SharedS10A6L5StarR255J229T4Kind0Row870,n41SharedS10A6L5StarR255J229T4Kind0Row876,n41SharedS10A6L5StarR255J229T4Kind0Row877,n41SharedS10A6L5StarR255J229T4Kind0Row880,n41SharedS10A6L5StarR255J229T4Kind0Row881,n41SharedS10A6L5StarR255J229T4Kind0Row883,n41SharedS10A6L5StarR255J229T4Kind0Row884,n41SharedS10A6L5StarR255J229T4Kind0Row885]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk22_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [859, 866, 867, 869, 870, 876, 877, 880, 881, 883, 884, 885] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk22, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk22_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row859_sub : n41SharedS10A6L5StarR255J229T4Kind0Row859 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row859_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row866_sub : n41SharedS10A6L5StarR255J229T4Kind0Row866 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row866_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row867_sub : n41SharedS10A6L5StarR255J229T4Kind0Row867 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row867_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row869_sub : n41SharedS10A6L5StarR255J229T4Kind0Row869 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row869_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row870_sub : n41SharedS10A6L5StarR255J229T4Kind0Row870 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row870_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row876_sub : n41SharedS10A6L5StarR255J229T4Kind0Row876 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row876_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row877_sub : n41SharedS10A6L5StarR255J229T4Kind0Row877 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row877_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row880_sub : n41SharedS10A6L5StarR255J229T4Kind0Row880 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row880_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row881_sub : n41SharedS10A6L5StarR255J229T4Kind0Row881 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row881_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row883_sub : n41SharedS10A6L5StarR255J229T4Kind0Row883 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row883_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row884_sub : n41SharedS10A6L5StarR255J229T4Kind0Row884 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row884_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row885_sub : n41SharedS10A6L5StarR255J229T4Kind0Row885 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row885_sub
end ProofLab.Erdos1011N41
