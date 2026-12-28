import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1149 : Erdos1011Row := ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1155 : Erdos1011Row := ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1156 : Erdos1011Row := ⟨[(49, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1158 : Erdos1011Row := ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1159 : Erdos1011Row := ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1162 : Erdos1011Row := ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1165 : Erdos1011Row := ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1175 : Erdos1011Row := ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1177 : Erdos1011Row := ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1178 : Erdos1011Row := ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1180 : Erdos1011Row := ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1182 : Erdos1011Row := ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk30 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1149,n41SharedS10A5L5R253J101T4Kind0Row1155,n41SharedS10A5L5R253J101T4Kind0Row1156,n41SharedS10A5L5R253J101T4Kind0Row1158,n41SharedS10A5L5R253J101T4Kind0Row1159,n41SharedS10A5L5R253J101T4Kind0Row1162,n41SharedS10A5L5R253J101T4Kind0Row1165,n41SharedS10A5L5R253J101T4Kind0Row1175,n41SharedS10A5L5R253J101T4Kind0Row1177,n41SharedS10A5L5R253J101T4Kind0Row1178,n41SharedS10A5L5R253J101T4Kind0Row1180,n41SharedS10A5L5R253J101T4Kind0Row1182]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk30_eq : n41SharedS10A5L5R253J101T4Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1149, 1155, 1156, 1158, 1159, 1162, 1165, 1175, 1177, 1178, 1180, 1182] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk30_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk30, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk30_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1149_sub : n41SharedS10A5L5R253J101T4Kind0Row1149 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1149_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1155_sub : n41SharedS10A5L5R253J101T4Kind0Row1155 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1155_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1156_sub : n41SharedS10A5L5R253J101T4Kind0Row1156 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1156_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1158_sub : n41SharedS10A5L5R253J101T4Kind0Row1158 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1158_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1159_sub : n41SharedS10A5L5R253J101T4Kind0Row1159 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1159_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1162_sub : n41SharedS10A5L5R253J101T4Kind0Row1162 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1162_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1165_sub : n41SharedS10A5L5R253J101T4Kind0Row1165 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1165_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1175_sub : n41SharedS10A5L5R253J101T4Kind0Row1175 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1175_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1177_sub : n41SharedS10A5L5R253J101T4Kind0Row1177 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1177_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1178_sub : n41SharedS10A5L5R253J101T4Kind0Row1178 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1178_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1180_sub : n41SharedS10A5L5R253J101T4Kind0Row1180 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1180_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1182_sub : n41SharedS10A5L5R253J101T4Kind0Row1182 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1182_sub
end ProofLab.Erdos1011N41
