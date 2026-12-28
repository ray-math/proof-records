import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1047 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1048 : Erdos1011Row := ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1051 : Erdos1011Row := ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1054 : Erdos1011Row := ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1055 : Erdos1011Row := ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1059 : Erdos1011Row := ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1062 : Erdos1011Row := ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1065 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1066 : Erdos1011Row := ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1070 : Erdos1011Row := ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1072 : Erdos1011Row := ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1073 : Erdos1011Row := ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1047,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1048,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1051,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1054,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1055,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1059,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1062,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1065,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1066,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1070,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1072,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1073]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1047, 1048, 1051, 1054, 1055, 1059, 1062, 1065, 1066, 1070, 1072, 1073] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1047_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1047 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1047_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1048_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1048 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1048_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1051_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1051 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1051_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1054_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1054 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1054_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1055_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1055 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1055_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1059_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1059 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1059_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1062_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1062 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1062_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1065_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1065 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1065_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1066_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1066 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1066_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1070_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1070 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1070_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1072_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1072 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1072_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1073_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1073 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1073_sub
end ProofLab.Erdos1011N41
