import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2522 : Erdos1011Row := ⟨[(47, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2526 : Erdos1011Row := ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2528 : Erdos1011Row := ⟨[(78, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2534 : Erdos1011Row := ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2546 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2547 : Erdos1011Row := ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2550 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2551 : Erdos1011Row := ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2553 : Erdos1011Row := ⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2559 : Erdos1011Row := ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2560 : Erdos1011Row := ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2566 : Erdos1011Row := ⟨[(58, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk60 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2522,n41SharedS10A6L5StarR511J229T2Kind0Row2526,n41SharedS10A6L5StarR511J229T2Kind0Row2528,n41SharedS10A6L5StarR511J229T2Kind0Row2534,n41SharedS10A6L5StarR511J229T2Kind0Row2546,n41SharedS10A6L5StarR511J229T2Kind0Row2547,n41SharedS10A6L5StarR511J229T2Kind0Row2550,n41SharedS10A6L5StarR511J229T2Kind0Row2551,n41SharedS10A6L5StarR511J229T2Kind0Row2553,n41SharedS10A6L5StarR511J229T2Kind0Row2559,n41SharedS10A6L5StarR511J229T2Kind0Row2560,n41SharedS10A6L5StarR511J229T2Kind0Row2566]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk60_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2522, 2526, 2528, 2534, 2546, 2547, 2550, 2551, 2553, 2559, 2560, 2566] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk60, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk60_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2522_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2522 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2522_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2526_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2526 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2526_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2528_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2528 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2528_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2534_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2534 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2534_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2546_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2546 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2546_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2547_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2547 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2547_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2550_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2550 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2550_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2551_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2551 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2551_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2553_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2553 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2553_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2559_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2559 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2559_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2560_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2560 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2560_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2566_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2566 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2566_sub
end ProofLab.Erdos1011N41
