import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1565 : Erdos1011Row := ⟨[(79, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1567 : Erdos1011Row := ⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1568 : Erdos1011Row := ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1571 : Erdos1011Row := ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1572 : Erdos1011Row := ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1574 : Erdos1011Row := ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1577 : Erdos1011Row := ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1578 : Erdos1011Row := ⟨[(36, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1579 : Erdos1011Row := ⟨[(37, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1586 : Erdos1011Row := ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1587 : Erdos1011Row := ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1589 : Erdos1011Row := ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk46 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1565,n41SharedS10A6L5StarR255J229T4Kind0Row1567,n41SharedS10A6L5StarR255J229T4Kind0Row1568,n41SharedS10A6L5StarR255J229T4Kind0Row1571,n41SharedS10A6L5StarR255J229T4Kind0Row1572,n41SharedS10A6L5StarR255J229T4Kind0Row1574,n41SharedS10A6L5StarR255J229T4Kind0Row1577,n41SharedS10A6L5StarR255J229T4Kind0Row1578,n41SharedS10A6L5StarR255J229T4Kind0Row1579,n41SharedS10A6L5StarR255J229T4Kind0Row1586,n41SharedS10A6L5StarR255J229T4Kind0Row1587,n41SharedS10A6L5StarR255J229T4Kind0Row1589]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk46_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1565, 1567, 1568, 1571, 1572, 1574, 1577, 1578, 1579, 1586, 1587, 1589] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk46, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk46_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1565_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1565 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1565_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1567_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1567 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1567_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1568_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1568 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1568_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1571_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1571 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1571_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1572_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1572 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1572_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1574_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1574 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1574_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1577_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1577 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1577_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1578_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1578 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1578_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1579_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1579 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1579_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1586_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1586 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1586_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1587_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1587 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1587_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1589_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1589 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1589_sub
end ProofLab.Erdos1011N41
