import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row400 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row403 : Erdos1011Row := ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row404 : Erdos1011Row := ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row407 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row408 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row409 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row410 : Erdos1011Row := ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row411 : Erdos1011Row := ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row417 : Erdos1011Row := ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row418 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row432 : Erdos1011Row := ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row433 : Erdos1011Row := ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row400,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row403,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row404,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row407,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row408,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row409,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row410,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row411,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row417,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row418,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row432,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row433]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [400, 403, 404, 407, 408, 409, 410, 411, 417, 418, 432, 433] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row400_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row400 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row400_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row403_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row403 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row403_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row404_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row404 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row404_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row407_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row407 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row407_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row408_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row408 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row408_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row409_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row409 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row409_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row410_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row410 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row410_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row411_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row411 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row411_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row417_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row417 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row417_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row418_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row418 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row418_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row432_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row432 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row432_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row433_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row433 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row433_sub
end ProofLab.Erdos1011N41
