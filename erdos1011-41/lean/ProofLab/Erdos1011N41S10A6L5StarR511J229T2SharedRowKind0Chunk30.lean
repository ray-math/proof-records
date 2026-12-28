import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1098 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1099 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1100 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1104 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1106 : Erdos1011Row := ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1111 : Erdos1011Row := ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1112 : Erdos1011Row := ⟨[(17, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1114 : Erdos1011Row := ⟨[(45, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1115 : Erdos1011Row := ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1116 : Erdos1011Row := ⟨[(47, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1120 : Erdos1011Row := ⟨[(58, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1129 : Erdos1011Row := ⟨[(28, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk30 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1098,n41SharedS10A6L5StarR511J229T2Kind0Row1099,n41SharedS10A6L5StarR511J229T2Kind0Row1100,n41SharedS10A6L5StarR511J229T2Kind0Row1104,n41SharedS10A6L5StarR511J229T2Kind0Row1106,n41SharedS10A6L5StarR511J229T2Kind0Row1111,n41SharedS10A6L5StarR511J229T2Kind0Row1112,n41SharedS10A6L5StarR511J229T2Kind0Row1114,n41SharedS10A6L5StarR511J229T2Kind0Row1115,n41SharedS10A6L5StarR511J229T2Kind0Row1116,n41SharedS10A6L5StarR511J229T2Kind0Row1120,n41SharedS10A6L5StarR511J229T2Kind0Row1129]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk30_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1098, 1099, 1100, 1104, 1106, 1111, 1112, 1114, 1115, 1116, 1120, 1129] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk30, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk30_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1098_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1098 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1098_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1099_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1099 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1099_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1100_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1100 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1100_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1104_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1104 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1104_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1106_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1106 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1106_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1111_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1111 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1111_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1112_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1112 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1112_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1114_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1114 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1114_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1115_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1115 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1115_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1116_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1116 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1116_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1120_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1120 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1120_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1129_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1129 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1129_sub
end ProofLab.Erdos1011N41
