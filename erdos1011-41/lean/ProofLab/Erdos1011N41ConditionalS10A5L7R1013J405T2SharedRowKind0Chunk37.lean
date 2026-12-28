import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1068 : Erdos1011Row := ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1069 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1071 : Erdos1011Row := ⟨[(89, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1074 : Erdos1011Row := ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1076 : Erdos1011Row := ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1078 : Erdos1011Row := ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1080 : Erdos1011Row := ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1081 : Erdos1011Row := ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1083 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1085 : Erdos1011Row := ⟨[(38, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1087 : Erdos1011Row := ⟨[(58, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1089 : Erdos1011Row := ⟨[(89, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1068,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1069,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1071,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1074,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1076,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1078,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1080,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1081,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1083,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1085,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1087,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1089]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1068, 1069, 1071, 1074, 1076, 1078, 1080, 1081, 1083, 1085, 1087, 1089] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1068_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1068 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1068_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1069_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1069 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1069_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1071_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1071 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1071_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1074_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1074 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1074_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1076_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1076 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1076_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1078_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1078 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1078_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1080_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1080 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1080_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1081_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1081 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1081_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1083_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1083 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1083_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1085_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1085 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1085_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1087_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1087 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1087_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1089_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1089 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1089_sub
end ProofLab.Erdos1011N41
