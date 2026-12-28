import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1344 : Erdos1011Row := ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1345 : Erdos1011Row := ⟨[(67, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1346 : Erdos1011Row := ⟨[(68, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1347 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1349 : Erdos1011Row := ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1350 : Erdos1011Row := ⟨[(89, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1353 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1354 : Erdos1011Row := ⟨[(38, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1356 : Erdos1011Row := ⟨[(67, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1357 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1358 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1360 : Erdos1011Row := ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1344,n41SharedConditionalS10A5L7R503J405T2Kind0Row1345,n41SharedConditionalS10A5L7R503J405T2Kind0Row1346,n41SharedConditionalS10A5L7R503J405T2Kind0Row1347,n41SharedConditionalS10A5L7R503J405T2Kind0Row1349,n41SharedConditionalS10A5L7R503J405T2Kind0Row1350,n41SharedConditionalS10A5L7R503J405T2Kind0Row1353,n41SharedConditionalS10A5L7R503J405T2Kind0Row1354,n41SharedConditionalS10A5L7R503J405T2Kind0Row1356,n41SharedConditionalS10A5L7R503J405T2Kind0Row1357,n41SharedConditionalS10A5L7R503J405T2Kind0Row1358,n41SharedConditionalS10A5L7R503J405T2Kind0Row1360]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1344, 1345, 1346, 1347, 1349, 1350, 1353, 1354, 1356, 1357, 1358, 1360] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1344_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1344 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1344_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1345_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1345 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1345_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1346_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1346 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1346_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1347_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1347 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1347_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1349_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1349 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1349_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1350_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1350 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1350_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1353_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1353 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1353_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1354_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1354 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1354_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1356_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1356 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1356_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1357_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1357 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1357_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1358_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1358 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1358_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1360_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1360 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1360_sub
end ProofLab.Erdos1011N41
