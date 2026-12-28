import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row407 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row408 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row409 : Erdos1011Row := ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row417 : Erdos1011Row := ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row418 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row432 : Erdos1011Row := ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row433 : Erdos1011Row := ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row434 : Erdos1011Row := ⟨[(17, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row446 : Erdos1011Row := ⟨[(2, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row447 : Erdos1011Row := ⟨[(5, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row448 : Erdos1011Row := ⟨[(6, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row449 : Erdos1011Row := ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk9 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row407,n41SharedS10A6L5StarR255J229T4Kind0Row408,n41SharedS10A6L5StarR255J229T4Kind0Row409,n41SharedS10A6L5StarR255J229T4Kind0Row417,n41SharedS10A6L5StarR255J229T4Kind0Row418,n41SharedS10A6L5StarR255J229T4Kind0Row432,n41SharedS10A6L5StarR255J229T4Kind0Row433,n41SharedS10A6L5StarR255J229T4Kind0Row434,n41SharedS10A6L5StarR255J229T4Kind0Row446,n41SharedS10A6L5StarR255J229T4Kind0Row447,n41SharedS10A6L5StarR255J229T4Kind0Row448,n41SharedS10A6L5StarR255J229T4Kind0Row449]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk9_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [407, 408, 409, 417, 418, 432, 433, 434, 446, 447, 448, 449] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk9, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row407_sub : n41SharedS10A6L5StarR255J229T4Kind0Row407 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row407_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row408_sub : n41SharedS10A6L5StarR255J229T4Kind0Row408 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row408_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row409_sub : n41SharedS10A6L5StarR255J229T4Kind0Row409 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row409_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row417_sub : n41SharedS10A6L5StarR255J229T4Kind0Row417 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row417_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row418_sub : n41SharedS10A6L5StarR255J229T4Kind0Row418 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row418_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row432_sub : n41SharedS10A6L5StarR255J229T4Kind0Row432 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row432_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row433_sub : n41SharedS10A6L5StarR255J229T4Kind0Row433 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row433_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row434_sub : n41SharedS10A6L5StarR255J229T4Kind0Row434 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row434_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row446_sub : n41SharedS10A6L5StarR255J229T4Kind0Row446 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row446_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row447_sub : n41SharedS10A6L5StarR255J229T4Kind0Row447 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row447_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row448_sub : n41SharedS10A6L5StarR255J229T4Kind0Row448 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row448_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row449_sub : n41SharedS10A6L5StarR255J229T4Kind0Row449 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row449_sub
end ProofLab.Erdos1011N41
