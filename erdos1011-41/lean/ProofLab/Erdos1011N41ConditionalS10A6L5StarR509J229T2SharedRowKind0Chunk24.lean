import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row857 : Erdos1011Row := ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row858 : Erdos1011Row := ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row859 : Erdos1011Row := ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row862 : Erdos1011Row := ⟨[(58, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row863 : Erdos1011Row := ⟨[(78, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row866 : Erdos1011Row := ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row867 : Erdos1011Row := ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row873 : Erdos1011Row := ⟨[(58, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row874 : Erdos1011Row := ⟨[(78, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row876 : Erdos1011Row := ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row877 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row878 : Erdos1011Row := ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row857,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row858,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row859,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row862,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row863,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row866,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row867,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row873,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row874,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row876,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row877,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row878]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [857, 858, 859, 862, 863, 866, 867, 873, 874, 876, 877, 878] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row857_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row857 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row857_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row858_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row858 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row858_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row859_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row859 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row859_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row862_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row862 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row862_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row863_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row863 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row863_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row866_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row866 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row866_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row867_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row867 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row867_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row873_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row873 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row873_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row874_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row874 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row874_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row876_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row876 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row876_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row877_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row877 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row877_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row878_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row878 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row878_sub
end ProofLab.Erdos1011N41
