import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1145 : Erdos1011Row := ⟨[(14, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1146 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1148 : Erdos1011Row := ⟨[(45, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1149 : Erdos1011Row := ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1150 : Erdos1011Row := ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1154 : Erdos1011Row := ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1155 : Erdos1011Row := ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1156 : Erdos1011Row := ⟨[(49, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1157 : Erdos1011Row := ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1158 : Erdos1011Row := ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1159 : Erdos1011Row := ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1162 : Erdos1011Row := ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk41 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1145,n41SharedS10A5L5R127J101T2Kind0Row1146,n41SharedS10A5L5R127J101T2Kind0Row1148,n41SharedS10A5L5R127J101T2Kind0Row1149,n41SharedS10A5L5R127J101T2Kind0Row1150,n41SharedS10A5L5R127J101T2Kind0Row1154,n41SharedS10A5L5R127J101T2Kind0Row1155,n41SharedS10A5L5R127J101T2Kind0Row1156,n41SharedS10A5L5R127J101T2Kind0Row1157,n41SharedS10A5L5R127J101T2Kind0Row1158,n41SharedS10A5L5R127J101T2Kind0Row1159,n41SharedS10A5L5R127J101T2Kind0Row1162]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk41_eq : n41SharedS10A5L5R127J101T2Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1145, 1146, 1148, 1149, 1150, 1154, 1155, 1156, 1157, 1158, 1159, 1162] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk41_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk41, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk41_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1145_sub : n41SharedS10A5L5R127J101T2Kind0Row1145 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1145_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1146_sub : n41SharedS10A5L5R127J101T2Kind0Row1146 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1146_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1148_sub : n41SharedS10A5L5R127J101T2Kind0Row1148 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1148_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1149_sub : n41SharedS10A5L5R127J101T2Kind0Row1149 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1149_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1150_sub : n41SharedS10A5L5R127J101T2Kind0Row1150 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1150_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1154_sub : n41SharedS10A5L5R127J101T2Kind0Row1154 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1154_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1155_sub : n41SharedS10A5L5R127J101T2Kind0Row1155 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1155_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1156_sub : n41SharedS10A5L5R127J101T2Kind0Row1156 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1156_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1157_sub : n41SharedS10A5L5R127J101T2Kind0Row1157 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1157_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1158_sub : n41SharedS10A5L5R127J101T2Kind0Row1158 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1158_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1159_sub : n41SharedS10A5L5R127J101T2Kind0Row1159 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1159_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1162_sub : n41SharedS10A5L5R127J101T2Kind0Row1162 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1162_sub
end ProofLab.Erdos1011N41
