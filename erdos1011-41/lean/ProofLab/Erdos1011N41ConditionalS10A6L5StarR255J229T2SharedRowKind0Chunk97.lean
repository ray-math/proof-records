import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2394 : Erdos1011Row := ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2400 : Erdos1011Row := ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2402 : Erdos1011Row := ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2403 : Erdos1011Row := ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2404 : Erdos1011Row := ⟨[(78, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2405 : Erdos1011Row := ⟨[(79, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2409 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2414 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2415 : Erdos1011Row := ⟨[(78, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2416 : Erdos1011Row := ⟨[(79, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2394,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2399,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2400,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2402,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2403,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2404,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2405,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2408,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2409,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2414,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2415,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2416]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2394, 2399, 2400, 2402, 2403, 2404, 2405, 2408, 2409, 2414, 2415, 2416] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2394_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2394 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2394_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2399_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2399 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2399_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2400_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2400 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2400_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2402_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2402 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2402_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2403_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2403 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2403_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2404_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2404 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2404_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2405_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2405 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2405_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2408_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2408 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2408_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2409_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2409 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2409_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2414_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2414 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2414_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2415_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2415 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2415_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2416_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2416 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk97_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2416_sub
end ProofLab.Erdos1011N41
