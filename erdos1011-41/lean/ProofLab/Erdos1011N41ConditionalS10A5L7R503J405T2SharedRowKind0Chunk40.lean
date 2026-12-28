import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1043 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1044 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1045 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1046 : Erdos1011Row := ⟨[(89, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1049 : Erdos1011Row := ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1050 : Erdos1011Row := ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1051 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1053 : Erdos1011Row := ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1055 : Erdos1011Row := ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1057 : Erdos1011Row := ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1058 : Erdos1011Row := ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1059 : Erdos1011Row := ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1043,n41SharedConditionalS10A5L7R503J405T2Kind0Row1044,n41SharedConditionalS10A5L7R503J405T2Kind0Row1045,n41SharedConditionalS10A5L7R503J405T2Kind0Row1046,n41SharedConditionalS10A5L7R503J405T2Kind0Row1049,n41SharedConditionalS10A5L7R503J405T2Kind0Row1050,n41SharedConditionalS10A5L7R503J405T2Kind0Row1051,n41SharedConditionalS10A5L7R503J405T2Kind0Row1053,n41SharedConditionalS10A5L7R503J405T2Kind0Row1055,n41SharedConditionalS10A5L7R503J405T2Kind0Row1057,n41SharedConditionalS10A5L7R503J405T2Kind0Row1058,n41SharedConditionalS10A5L7R503J405T2Kind0Row1059]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1043, 1044, 1045, 1046, 1049, 1050, 1051, 1053, 1055, 1057, 1058, 1059] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1043_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1043 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1043_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1044_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1044 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1044_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1045_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1045 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1045_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1046_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1046 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1046_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1049_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1049 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1049_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1050_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1050 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1050_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1051_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1051 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1051_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1053_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1053 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1053_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1055_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1055 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1055_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1057_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1057 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1057_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1058_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1058 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1058_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1059_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1059 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1059_sub
end ProofLab.Erdos1011N41
