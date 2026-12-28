import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row861 : Erdos1011Row := ⟨[(38, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row866 : Erdos1011Row := ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row873 : Erdos1011Row := ⟨[(14, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row874 : Erdos1011Row := ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row875 : Erdos1011Row := ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row877 : Erdos1011Row := ⟨[(45, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row878 : Erdos1011Row := ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row879 : Erdos1011Row := ⟨[(48, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row888 : Erdos1011Row := ⟨[(45, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row907 : Erdos1011Row := ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row931 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row938 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row861,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row866,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row873,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row874,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row875,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row877,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row878,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row879,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row888,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row907,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row931,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row938]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [861, 866, 873, 874, 875, 877, 878, 879, 888, 907, 931, 938] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row861_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row861 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row861_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row866_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row866 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row866_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row873_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row873 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row873_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row874_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row874 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row874_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row875_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row875 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row875_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row877_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row877 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row877_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row878_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row878 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row878_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row879_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row879 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row879_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row888_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row888 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row888_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row907_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row907 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row907_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row931_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row931 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row931_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row938_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row938 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row938_sub
end ProofLab.Erdos1011N41
