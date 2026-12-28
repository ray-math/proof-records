import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1031 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1034 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1036 : Erdos1011Row := ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1037 : Erdos1011Row := ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1043 : Erdos1011Row := ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1047 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1050 : Erdos1011Row := ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1052 : Erdos1011Row := ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1053 : Erdos1011Row := ⟨[(78, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1055 : Erdos1011Row := ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1056 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1057 : Erdos1011Row := ⟨[(37, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1031,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1034,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1036,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1037,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1043,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1047,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1050,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1052,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1053,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1055,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1056,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1057]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1031, 1034, 1036, 1037, 1043, 1047, 1050, 1052, 1053, 1055, 1056, 1057] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1031_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1031 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1031_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1034_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1034 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1034_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1036_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1036 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1036_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1037_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1037 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1037_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1043_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1043 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1043_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1047_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1047 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1047_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1050_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1050 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1050_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1052_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1052 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1052_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1053_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1053 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1053_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1055_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1055 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1055_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1056_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1056 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1056_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1057_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1057 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1057_sub
end ProofLab.Erdos1011N41
