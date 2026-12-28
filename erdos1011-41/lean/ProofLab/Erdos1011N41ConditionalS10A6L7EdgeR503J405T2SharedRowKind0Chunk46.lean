import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1417 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1418 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1424 : Erdos1011Row := ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1425 : Erdos1011Row := ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1426 : Erdos1011Row := ⟨[(18, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1429 : Erdos1011Row := ⟨[(37, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1430 : Erdos1011Row := ⟨[(38, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1432 : Erdos1011Row := ⟨[(67, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1434 : Erdos1011Row := ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1443 : Erdos1011Row := ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1444 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1445 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1417,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1418,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1424,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1425,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1426,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1429,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1430,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1432,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1434,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1443,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1444,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1445]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1417, 1418, 1424, 1425, 1426, 1429, 1430, 1432, 1434, 1443, 1444, 1445] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1417_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1417 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1417_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1418_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1418 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1418_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1424_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1424 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1424_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1425_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1425 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1425_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1426_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1426 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1426_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1429_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1429 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1429_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1430_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1430 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1430_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1432_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1432 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1432_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1434_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1434 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1434_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1443_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1443 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1443_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1444_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1444 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1444_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1445_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1445 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1445_sub
end ProofLab.Erdos1011N41
