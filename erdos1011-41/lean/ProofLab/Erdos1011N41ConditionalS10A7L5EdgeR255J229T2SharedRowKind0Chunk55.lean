import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2607 : Erdos1011Row := ⟨[(39, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2619 : Erdos1011Row := ⟨[(3, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2623 : Erdos1011Row := ⟨[(8, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2625 : Erdos1011Row := ⟨[(35, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2626 : Erdos1011Row := ⟨[(36, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2627 : Erdos1011Row := ⟨[(37, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2628 : Erdos1011Row := ⟨[(38, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2629 : Erdos1011Row := ⟨[(39, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2642 : Erdos1011Row := ⟨[(15, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2643 : Erdos1011Row := ⟨[(16, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2644 : Erdos1011Row := ⟨[(17, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2647 : Erdos1011Row := ⟨[(35, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2607,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2619,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2623,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2625,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2626,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2627,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2628,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2629,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2642,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2643,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2644,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2647]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2607, 2619, 2623, 2625, 2626, 2627, 2628, 2629, 2642, 2643, 2644, 2647] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2607_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2607 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2607_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2619_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2619 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2619_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2623_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2623 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2623_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2625_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2625 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2625_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2626_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2626 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2626_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2627_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2627 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2627_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2628_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2628 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2628_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2629_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2629 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2629_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2642_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2642 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2642_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2643_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2643 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2643_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2644_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2644 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2644_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2647_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2647 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2647_sub
end ProofLab.Erdos1011N41
