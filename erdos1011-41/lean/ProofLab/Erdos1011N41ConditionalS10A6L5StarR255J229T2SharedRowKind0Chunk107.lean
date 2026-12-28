import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2599 : Erdos1011Row := ⟨[(59, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2601 : Erdos1011Row := ⟨[(68, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2602 : Erdos1011Row := ⟨[(69, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2603 : Erdos1011Row := ⟨[(78, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2604 : Erdos1011Row := ⟨[(79, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2607 : Erdos1011Row := ⟨[(45, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2608 : Erdos1011Row := ⟨[(46, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2609 : Erdos1011Row := ⟨[(47, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2610 : Erdos1011Row := ⟨[(48, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2611 : Erdos1011Row := ⟨[(49, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2614 : Erdos1011Row := ⟨[(58, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2615 : Erdos1011Row := ⟨[(59, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2599,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2601,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2602,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2603,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2604,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2607,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2608,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2609,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2610,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2611,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2614,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2615]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2599, 2601, 2602, 2603, 2604, 2607, 2608, 2609, 2610, 2611, 2614, 2615] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2599_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2599 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2599_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2601_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2601 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2601_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2602_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2602 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2602_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2603_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2603 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2603_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2604_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2604 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2604_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2607_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2607 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2607_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2608_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2608 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2608_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2609_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2609 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2609_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2610_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2610 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2610_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2611_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2611 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2611_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2614_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2614 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2614_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2615_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2615 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2615_sub
end ProofLab.Erdos1011N41
