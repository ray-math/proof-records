import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1004 : Erdos1011Row := ⟨[(78, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1009 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1012 : Erdos1011Row := ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1014 : Erdos1011Row := ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1015 : Erdos1011Row := ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1031 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1034 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1036 : Erdos1011Row := ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1037 : Erdos1011Row := ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1043 : Erdos1011Row := ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1047 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1050 : Erdos1011Row := ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1004,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1009,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1012,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1014,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1015,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1031,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1034,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1036,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1037,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1043,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1047,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1050]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1004, 1009, 1012, 1014, 1015, 1031, 1034, 1036, 1037, 1043, 1047, 1050] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1004_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1004 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1004_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1009_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1009 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1009_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1012_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1012 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1012_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1014_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1014 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1014_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1015_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1015 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1015_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1031_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1031 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1031_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1034_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1034 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1034_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1036_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1036 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1036_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1037_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1037 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1037_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1043_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1043 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1043_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1047_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1047 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1047_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1050_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1050 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1050_sub
end ProofLab.Erdos1011N41
