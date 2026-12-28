import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row795 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row797 : Erdos1011Row := ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row798 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row800 : Erdos1011Row := ⟨[(47, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row801 : Erdos1011Row := ⟨[(48, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row806 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row807 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row808 : Erdos1011Row := ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row809 : Erdos1011Row := ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row817 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row819 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row820 : Erdos1011Row := ⟨[(78, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row795,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row797,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row798,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row800,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row801,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row806,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row807,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row808,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row809,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row817,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row819,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row820]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [795, 797, 798, 800, 801, 806, 807, 808, 809, 817, 819, 820] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row795_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row795 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row795_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row797_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row797 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row797_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row798_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row798 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row798_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row800_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row800 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row800_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row801_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row801 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row801_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row806_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row806 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row806_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row807_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row807 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row807_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row808_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row808 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row808_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row809_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row809 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row809_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row817_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row817 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row817_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row819_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row819 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row819_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row820_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row820 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row820_sub
end ProofLab.Erdos1011N41
