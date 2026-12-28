import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1450 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1451 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1452 : Erdos1011Row := ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1453 : Erdos1011Row := ⟨[(18, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1459 : Erdos1011Row := ⟨[(67, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1460 : Erdos1011Row := ⟨[(68, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1461 : Erdos1011Row := ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1467 : Erdos1011Row := ⟨[(26, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1470 : Erdos1011Row := ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1474 : Erdos1011Row := ⟨[(49, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1475 : Erdos1011Row := ⟨[(67, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1476 : Erdos1011Row := ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1450,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1451,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1452,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1453,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1459,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1460,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1461,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1467,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1470,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1474,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1475,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1476]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1450, 1451, 1452, 1453, 1459, 1460, 1461, 1467, 1470, 1474, 1475, 1476] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1450_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1450 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1450_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1451_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1451 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1451_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1452_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1452 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1452_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1453_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1453 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1453_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1459_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1459 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1459_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1460_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1460 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1460_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1461_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1461 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1461_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1467_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1467 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1467_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1470_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1470 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1470_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1474_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1474 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1474_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1475_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1475 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1475_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1476_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1476 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1476_sub
end ProofLab.Erdos1011N41
