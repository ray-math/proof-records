import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1154 : Erdos1011Row := ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1155 : Erdos1011Row := ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1157 : Erdos1011Row := ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1158 : Erdos1011Row := ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1159 : Erdos1011Row := ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1162 : Erdos1011Row := ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1163 : Erdos1011Row := ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1164 : Erdos1011Row := ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1165 : Erdos1011Row := ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1167 : Erdos1011Row := ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1170 : Erdos1011Row := ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1171 : Erdos1011Row := ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1154,n41SharedConditionalS10A5L5R255J229T2Kind0Row1155,n41SharedConditionalS10A5L5R255J229T2Kind0Row1157,n41SharedConditionalS10A5L5R255J229T2Kind0Row1158,n41SharedConditionalS10A5L5R255J229T2Kind0Row1159,n41SharedConditionalS10A5L5R255J229T2Kind0Row1162,n41SharedConditionalS10A5L5R255J229T2Kind0Row1163,n41SharedConditionalS10A5L5R255J229T2Kind0Row1164,n41SharedConditionalS10A5L5R255J229T2Kind0Row1165,n41SharedConditionalS10A5L5R255J229T2Kind0Row1167,n41SharedConditionalS10A5L5R255J229T2Kind0Row1170,n41SharedConditionalS10A5L5R255J229T2Kind0Row1171]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1154, 1155, 1157, 1158, 1159, 1162, 1163, 1164, 1165, 1167, 1170, 1171] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1154_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1154 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1154_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1155_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1155 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1155_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1157_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1157 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1157_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1158_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1158 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1158_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1159_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1159 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1159_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1162_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1162 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1162_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1163_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1163 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1163_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1164_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1164 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1164_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1165_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1165 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1165_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1167_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1167 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1167_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1170_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1170 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1170_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1171_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1171 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1171_sub
end ProofLab.Erdos1011N41
