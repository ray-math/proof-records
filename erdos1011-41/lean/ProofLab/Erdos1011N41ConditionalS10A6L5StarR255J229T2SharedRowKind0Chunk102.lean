import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2496 : Erdos1011Row := ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2497 : Erdos1011Row := ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2500 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2501 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2502 : Erdos1011Row := ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2505 : Erdos1011Row := ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2506 : Erdos1011Row := ⟨[(47, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2507 : Erdos1011Row := ⟨[(48, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2508 : Erdos1011Row := ⟨[(49, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2510 : Erdos1011Row := ⟨[(68, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2511 : Erdos1011Row := ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2512 : Erdos1011Row := ⟨[(78, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2496,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2497,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2500,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2501,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2502,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2505,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2506,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2507,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2508,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2510,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2511,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2512]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2496, 2497, 2500, 2501, 2502, 2505, 2506, 2507, 2508, 2510, 2511, 2512] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2496_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2496 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2496_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2497_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2497 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2497_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2500_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2500 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2500_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2501_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2501 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2501_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2502_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2502 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2502_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2505_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2505 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2505_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2506_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2506 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2506_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2507_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2507 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2507_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2508_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2508 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2508_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2510_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2510 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2510_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2511_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2511 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2511_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2512_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2512 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2512_sub
end ProofLab.Erdos1011N41
