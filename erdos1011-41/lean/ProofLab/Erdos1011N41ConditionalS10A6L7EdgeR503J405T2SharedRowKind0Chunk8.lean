import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row280 : Erdos1011Row := ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row281 : Erdos1011Row := ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row284 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row285 : Erdos1011Row := ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row287 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row288 : Erdos1011Row := ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row292 : Erdos1011Row := ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row294 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row295 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row296 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row299 : Erdos1011Row := ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row302 : Erdos1011Row := ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row280,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row281,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row284,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row285,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row287,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row288,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row292,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row294,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row295,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row296,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row299,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row302]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [280, 281, 284, 285, 287, 288, 292, 294, 295, 296, 299, 302] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row280_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row280 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row280_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row281_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row281 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row281_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row284_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row284 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row284_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row285_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row285 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row285_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row287_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row287 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row287_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row288_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row288 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row288_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row292_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row292 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row292_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row294_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row294 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row294_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row295_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row295 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row295_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row296_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row296 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row296_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row299_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row299 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row299_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row302_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row302 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row302_sub
end ProofLab.Erdos1011N41
