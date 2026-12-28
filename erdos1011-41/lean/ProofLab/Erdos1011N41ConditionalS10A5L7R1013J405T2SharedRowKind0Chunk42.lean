import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1190 : Erdos1011Row := ⟨[(89, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1195 : Erdos1011Row := ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1198 : Erdos1011Row := ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1200 : Erdos1011Row := ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1201 : Erdos1011Row := ⟨[(89, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1207 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1208 : Erdos1011Row := ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1213 : Erdos1011Row := ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1218 : Erdos1011Row := ⟨[(79, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1222 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1223 : Erdos1011Row := ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1225 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1190,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1195,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1198,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1200,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1201,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1207,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1208,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1213,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1218,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1222,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1223,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1225]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1190, 1195, 1198, 1200, 1201, 1207, 1208, 1213, 1218, 1222, 1223, 1225] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1190_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1190 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1190_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1195_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1195 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1195_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1198_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1198 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1198_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1200_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1200 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1200_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1201_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1201 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1201_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1207_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1207 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1207_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1208_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1208 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1208_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1213_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1213 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1213_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1218_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1218 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1218_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1222_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1222 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1222_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1223_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1223 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1223_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1225_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1225 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1225_sub
end ProofLab.Erdos1011N41
