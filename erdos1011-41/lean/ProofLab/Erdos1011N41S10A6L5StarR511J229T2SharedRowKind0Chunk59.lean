import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2475 : Erdos1011Row := ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2478 : Erdos1011Row := ⟨[(36, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2479 : Erdos1011Row := ⟨[(37, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2489 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2490 : Erdos1011Row := ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2494 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2496 : Erdos1011Row := ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2501 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2502 : Erdos1011Row := ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2505 : Erdos1011Row := ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2519 : Erdos1011Row := ⟨[(28, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2521 : Erdos1011Row := ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk59 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2475,n41SharedS10A6L5StarR511J229T2Kind0Row2478,n41SharedS10A6L5StarR511J229T2Kind0Row2479,n41SharedS10A6L5StarR511J229T2Kind0Row2489,n41SharedS10A6L5StarR511J229T2Kind0Row2490,n41SharedS10A6L5StarR511J229T2Kind0Row2494,n41SharedS10A6L5StarR511J229T2Kind0Row2496,n41SharedS10A6L5StarR511J229T2Kind0Row2501,n41SharedS10A6L5StarR511J229T2Kind0Row2502,n41SharedS10A6L5StarR511J229T2Kind0Row2505,n41SharedS10A6L5StarR511J229T2Kind0Row2519,n41SharedS10A6L5StarR511J229T2Kind0Row2521]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk59_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2475, 2478, 2479, 2489, 2490, 2494, 2496, 2501, 2502, 2505, 2519, 2521] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk59, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk59_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2475_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2475 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2475_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2478_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2478 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2478_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2479_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2479 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2479_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2489_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2489 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2489_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2490_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2490 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2490_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2494_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2494 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2494_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2496_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2496 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2496_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2501_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2501 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2501_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2502_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2502 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2502_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2505_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2505 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2505_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2519_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2519 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2519_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2521_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2521 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2521_sub
end ProofLab.Erdos1011N41
