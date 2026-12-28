import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row391 : Erdos1011Row := ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row396 : Erdos1011Row := ⟨[(18, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row397 : Erdos1011Row := ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row399 : Erdos1011Row := ⟨[(26, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row401 : Erdos1011Row := ⟨[(68, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row404 : Erdos1011Row := ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row405 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row409 : Erdos1011Row := ⟨[(18, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row411 : Erdos1011Row := ⟨[(38, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row412 : Erdos1011Row := ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row413 : Erdos1011Row := ⟨[(436, (1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row416 : Erdos1011Row := ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row391,n41SharedConditionalS10A5L7R1013J405T2Kind0Row396,n41SharedConditionalS10A5L7R1013J405T2Kind0Row397,n41SharedConditionalS10A5L7R1013J405T2Kind0Row399,n41SharedConditionalS10A5L7R1013J405T2Kind0Row401,n41SharedConditionalS10A5L7R1013J405T2Kind0Row404,n41SharedConditionalS10A5L7R1013J405T2Kind0Row405,n41SharedConditionalS10A5L7R1013J405T2Kind0Row409,n41SharedConditionalS10A5L7R1013J405T2Kind0Row411,n41SharedConditionalS10A5L7R1013J405T2Kind0Row412,n41SharedConditionalS10A5L7R1013J405T2Kind0Row413,n41SharedConditionalS10A5L7R1013J405T2Kind0Row416]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [391, 396, 397, 399, 401, 404, 405, 409, 411, 412, 413, 416] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row391_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row391 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row391_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row396_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row396 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row396_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row397_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row397 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row397_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row399_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row399 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row399_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row401_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row401 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row401_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row404_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row404 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row404_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row405_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row405 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row405_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row409_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row409 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row409_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row411_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row411 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row411_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row412_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row412 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row412_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row413_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row413 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row413_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row416_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row416 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row416_sub
end ProofLab.Erdos1011N41
