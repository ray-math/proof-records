import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1044 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1046 : Erdos1011Row := ⟨[(89, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1049 : Erdos1011Row := ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1051 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1053 : Erdos1011Row := ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1055 : Erdos1011Row := ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1057 : Erdos1011Row := ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1058 : Erdos1011Row := ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1060 : Erdos1011Row := ⟨[(89, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1063 : Erdos1011Row := ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1065 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1066 : Erdos1011Row := ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1044,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1046,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1049,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1051,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1053,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1055,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1057,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1058,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1060,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1063,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1065,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1066]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1044, 1046, 1049, 1051, 1053, 1055, 1057, 1058, 1060, 1063, 1065, 1066] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1044_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1044 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1044_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1046_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1046 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1046_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1049_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1049 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1049_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1051_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1051 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1051_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1053_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1053 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1053_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1055_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1055 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1055_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1057_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1057 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1057_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1058_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1058 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1058_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1060_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1060 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1060_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1063_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1063 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1063_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1065_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1065 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1065_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1066_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1066 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1066_sub
end ProofLab.Erdos1011N41
