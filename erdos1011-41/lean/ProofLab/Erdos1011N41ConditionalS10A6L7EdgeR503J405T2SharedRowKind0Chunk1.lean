import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row26 : Erdos1011Row := ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row29 : Erdos1011Row := ⟨[(5, (1 : Int)), (9, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row37 : Erdos1011Row := ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row39 : Erdos1011Row := ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row40 : Erdos1011Row := ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row41 : Erdos1011Row := ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row42 : Erdos1011Row := ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row43 : Erdos1011Row := ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row52 : Erdos1011Row := ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row26,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row29,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row36,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row37,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row38,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row39,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row40,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row41,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row42,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row43,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row49,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row52]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [26, 29, 36, 37, 38, 39, 40, 41, 42, 43, 49, 52] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row26_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row26 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row26_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row29_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row29 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row29_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row36_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row36 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row36_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row37_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row37 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row37_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row38_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row38 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row38_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row39_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row39 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row39_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row40_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row40 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row40_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row41_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row41 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row41_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row42_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row42 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row42_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row43_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row43 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row43_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row49_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row49 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row49_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row52_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row52 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row52_sub
end ProofLab.Erdos1011N41
