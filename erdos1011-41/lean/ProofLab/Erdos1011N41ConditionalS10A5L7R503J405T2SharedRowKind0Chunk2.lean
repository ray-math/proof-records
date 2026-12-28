import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row54 : Erdos1011Row := ⟨[(15, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row55 : Erdos1011Row := ⟨[(15, (1 : Int)), (17, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row58 : Erdos1011Row := ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row59 : Erdos1011Row := ⟨[(16, (1 : Int)), (18, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row62 : Erdos1011Row := ⟨[(17, (1 : Int)), (19, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row63 : Erdos1011Row := ⟨[(18, (1 : Int)), (19, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row66 : Erdos1011Row := ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row67 : Erdos1011Row := ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row68 : Erdos1011Row := ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row54,n41SharedConditionalS10A5L7R503J405T2Kind0Row55,n41SharedConditionalS10A5L7R503J405T2Kind0Row56,n41SharedConditionalS10A5L7R503J405T2Kind0Row58,n41SharedConditionalS10A5L7R503J405T2Kind0Row59,n41SharedConditionalS10A5L7R503J405T2Kind0Row62,n41SharedConditionalS10A5L7R503J405T2Kind0Row63,n41SharedConditionalS10A5L7R503J405T2Kind0Row64,n41SharedConditionalS10A5L7R503J405T2Kind0Row66,n41SharedConditionalS10A5L7R503J405T2Kind0Row67,n41SharedConditionalS10A5L7R503J405T2Kind0Row68,n41SharedConditionalS10A5L7R503J405T2Kind0Row69]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [54, 55, 56, 58, 59, 62, 63, 64, 66, 67, 68, 69] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row54_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row54 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row54_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row55_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row55 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row55_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row56_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row56 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row56_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row58_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row58 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row58_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row59_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row59 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row59_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row62_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row62 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row62_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row63_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row63 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row63_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row64_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row64 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row64_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row66_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row66 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row66_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row67_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row67 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row67_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row68_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row68 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row68_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row69_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row69 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row69_sub
end ProofLab.Erdos1011N41
