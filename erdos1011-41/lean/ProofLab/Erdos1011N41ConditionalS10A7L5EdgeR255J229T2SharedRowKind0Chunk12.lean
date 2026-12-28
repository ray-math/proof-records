import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row516 : Erdos1011Row := ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row518 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row521 : Erdos1011Row := ⟨[(366, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (38, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row522 : Erdos1011Row := ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row523 : Erdos1011Row := ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row524 : Erdos1011Row := ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row526 : Erdos1011Row := ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row527 : Erdos1011Row := ⟨[(374, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (48, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row528 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row529 : Erdos1011Row := ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row530 : Erdos1011Row := ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row561 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row516,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row518,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row521,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row522,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row523,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row524,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row526,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row527,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row528,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row529,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row530,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row561]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [516, 518, 521, 522, 523, 524, 526, 527, 528, 529, 530, 561] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row516_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row516 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row516_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row518_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row518 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row518_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row521_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row521 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row521_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row522_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row522 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row522_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row523_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row523 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row523_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row524_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row524 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row524_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row526_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row526 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row526_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row527_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row527 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row527_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row528_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row528 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row528_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row529_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row529 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row529_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row530_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row530 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row530_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row561_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row561 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row561_sub
end ProofLab.Erdos1011N41
