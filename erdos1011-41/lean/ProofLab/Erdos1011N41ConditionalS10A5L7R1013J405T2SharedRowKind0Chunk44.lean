import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1259 : Erdos1011Row := ⟨[(89, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1264 : Erdos1011Row := ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1267 : Erdos1011Row := ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1269 : Erdos1011Row := ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1270 : Erdos1011Row := ⟨[(89, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1272 : Erdos1011Row := ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1273 : Erdos1011Row := ⟨[(58, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1276 : Erdos1011Row := ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1277 : Erdos1011Row := ⟨[(89, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1279 : Erdos1011Row := ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1282 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1283 : Erdos1011Row := ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1259,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1264,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1267,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1269,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1270,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1272,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1273,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1276,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1277,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1279,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1282,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1283]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1259, 1264, 1267, 1269, 1270, 1272, 1273, 1276, 1277, 1279, 1282, 1283] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1259_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1259 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1259_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1264_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1264 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1264_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1267_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1267 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1267_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1269_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1269 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1269_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1270_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1270 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1270_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1272_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1272 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1272_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1273_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1273 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1273_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1276_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1276 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1276_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1277_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1277 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1277_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1279_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1279 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1279_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1282_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1282 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1282_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1283_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1283 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1283_sub
end ProofLab.Erdos1011N41
