import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row54 : Erdos1011Row := ⟨[(15, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row55 : Erdos1011Row := ⟨[(15, (1 : Int)), (17, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row58 : Erdos1011Row := ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row59 : Erdos1011Row := ⟨[(16, (1 : Int)), (18, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row61 : Erdos1011Row := ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row66 : Erdos1011Row := ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row67 : Erdos1011Row := ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row68 : Erdos1011Row := ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row75 : Erdos1011Row := ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row54,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row55,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row56,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row58,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row59,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row61,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row64,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row66,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row67,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row68,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row75,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row85]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [54, 55, 56, 58, 59, 61, 64, 66, 67, 68, 75, 85] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row54_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row54 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row54_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row55_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row55 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row55_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row56_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row56 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row56_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row58_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row58 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row58_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row59_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row59 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row59_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row61_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row61 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row61_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row64_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row64 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row64_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row66_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row66 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row66_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row67_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row67 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row67_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row68_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row68 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row68_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row75_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row75 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row75_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row85_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row85 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row85_sub
end ProofLab.Erdos1011N41
