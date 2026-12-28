import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row398 : Erdos1011Row := ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row399 : Erdos1011Row := ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row400 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row408 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row409 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row410 : Erdos1011Row := ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row411 : Erdos1011Row := ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row417 : Erdos1011Row := ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row418 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row432 : Erdos1011Row := ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row433 : Erdos1011Row := ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row434 : Erdos1011Row := ⟨[(17, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk8 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row398,n41SharedS10A6L5StarR511J229T2Kind0Row399,n41SharedS10A6L5StarR511J229T2Kind0Row400,n41SharedS10A6L5StarR511J229T2Kind0Row408,n41SharedS10A6L5StarR511J229T2Kind0Row409,n41SharedS10A6L5StarR511J229T2Kind0Row410,n41SharedS10A6L5StarR511J229T2Kind0Row411,n41SharedS10A6L5StarR511J229T2Kind0Row417,n41SharedS10A6L5StarR511J229T2Kind0Row418,n41SharedS10A6L5StarR511J229T2Kind0Row432,n41SharedS10A6L5StarR511J229T2Kind0Row433,n41SharedS10A6L5StarR511J229T2Kind0Row434]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk8_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [398, 399, 400, 408, 409, 410, 411, 417, 418, 432, 433, 434] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk8, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row398_sub : n41SharedS10A6L5StarR511J229T2Kind0Row398 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row398_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row399_sub : n41SharedS10A6L5StarR511J229T2Kind0Row399 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row399_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row400_sub : n41SharedS10A6L5StarR511J229T2Kind0Row400 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row400_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row408_sub : n41SharedS10A6L5StarR511J229T2Kind0Row408 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row408_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row409_sub : n41SharedS10A6L5StarR511J229T2Kind0Row409 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row409_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row410_sub : n41SharedS10A6L5StarR511J229T2Kind0Row410 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row410_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row411_sub : n41SharedS10A6L5StarR511J229T2Kind0Row411 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row411_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row417_sub : n41SharedS10A6L5StarR511J229T2Kind0Row417 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row417_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row418_sub : n41SharedS10A6L5StarR511J229T2Kind0Row418 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row418_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row432_sub : n41SharedS10A6L5StarR511J229T2Kind0Row432 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row432_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row433_sub : n41SharedS10A6L5StarR511J229T2Kind0Row433 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row433_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row434_sub : n41SharedS10A6L5StarR511J229T2Kind0Row434 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row434_sub
end ProofLab.Erdos1011N41
