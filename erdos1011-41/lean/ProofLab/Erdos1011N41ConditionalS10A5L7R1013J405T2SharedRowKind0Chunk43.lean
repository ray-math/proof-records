import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1226 : Erdos1011Row := ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1229 : Erdos1011Row := ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1230 : Erdos1011Row := ⟨[(89, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1234 : Erdos1011Row := ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1236 : Erdos1011Row := ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1237 : Erdos1011Row := ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1242 : Erdos1011Row := ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1245 : Erdos1011Row := ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1247 : Erdos1011Row := ⟨[(79, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1250 : Erdos1011Row := ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1256 : Erdos1011Row := ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1258 : Erdos1011Row := ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1226,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1229,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1230,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1234,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1236,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1237,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1242,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1245,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1247,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1250,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1256,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1258]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1226, 1229, 1230, 1234, 1236, 1237, 1242, 1245, 1247, 1250, 1256, 1258] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1226_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1226 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1226_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1229_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1229 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1229_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1230_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1230 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1230_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1234_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1234 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1234_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1236_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1236 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1236_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1237_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1237 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1237_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1242_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1242 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1242_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1245_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1245 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1245_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1247_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1247 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1247_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1250_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1250 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1250_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1256_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1256 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1256_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1258_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1258 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1258_sub
end ProofLab.Erdos1011N41
