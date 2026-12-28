import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row123 : Erdos1011Row := ⟨[(89, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row133 : Erdos1011Row := ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row154 : Erdos1011Row := ⟨[(5, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row155 : Erdos1011Row := ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row157 : Erdos1011Row := ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row159 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row160 : Erdos1011Row := ⟨[(5, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row162 : Erdos1011Row := ⟨[(142, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (35, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row163 : Erdos1011Row := ⟨[(13, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row164 : Erdos1011Row := ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row165 : Erdos1011Row := ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row172 : Erdos1011Row := ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row123,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row133,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row154,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row155,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row157,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row159,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row160,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row162,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row163,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row164,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row165,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row172]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [123, 133, 154, 155, 157, 159, 160, 162, 163, 164, 165, 172] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row123_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row123 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row123_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row133_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row133 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row133_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row154_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row154 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row154_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row155_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row155 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row155_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row157_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row157 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row157_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row159_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row159 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row159_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row160_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row160 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row160_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row162_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row162 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row162_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row163_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row163 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row163_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row164_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row164 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row164_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row165_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row165 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row165_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row172_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row172 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row172_sub
end ProofLab.Erdos1011N41
