import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row518 : Erdos1011Row := ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row523 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row524 : Erdos1011Row := ⟨[(28, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row526 : Erdos1011Row := ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row528 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row529 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row530 : Erdos1011Row := ⟨[(38, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row532 : Erdos1011Row := ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row533 : Erdos1011Row := ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row534 : Erdos1011Row := ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row536 : Erdos1011Row := ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row537 : Erdos1011Row := ⟨[(374, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (48, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row518,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row523,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row524,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row526,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row528,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row529,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row530,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row532,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row533,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row534,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row536,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row537]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [518, 523, 524, 526, 528, 529, 530, 532, 533, 534, 536, 537] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row518_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row518 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row518_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row523_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row523 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row523_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row524_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row524 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row524_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row526_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row526 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row526_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row528_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row528 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row528_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row529_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row529 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row529_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row530_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row530 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row530_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row532_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row532 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row532_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row533_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row533 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row533_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row534_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row534 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row534_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row536_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row536 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row536_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row537_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row537 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row537_sub
end ProofLab.Erdos1011N41
