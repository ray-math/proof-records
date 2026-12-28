import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row606 : Erdos1011Row := ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row609 : Erdos1011Row := ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row621 : Erdos1011Row := ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row624 : Erdos1011Row := ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row626 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row628 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row630 : Erdos1011Row := ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row631 : Erdos1011Row := ⟨[(36, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row636 : Erdos1011Row := ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row638 : Erdos1011Row := ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row640 : Erdos1011Row := ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row642 : Erdos1011Row := ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk15 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row606,n41SharedS10A6L5StarR255J229T4Kind0Row609,n41SharedS10A6L5StarR255J229T4Kind0Row621,n41SharedS10A6L5StarR255J229T4Kind0Row624,n41SharedS10A6L5StarR255J229T4Kind0Row626,n41SharedS10A6L5StarR255J229T4Kind0Row628,n41SharedS10A6L5StarR255J229T4Kind0Row630,n41SharedS10A6L5StarR255J229T4Kind0Row631,n41SharedS10A6L5StarR255J229T4Kind0Row636,n41SharedS10A6L5StarR255J229T4Kind0Row638,n41SharedS10A6L5StarR255J229T4Kind0Row640,n41SharedS10A6L5StarR255J229T4Kind0Row642]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk15_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk15 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [606, 609, 621, 624, 626, 628, 630, 631, 636, 638, 640, 642] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk15, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row606_sub : n41SharedS10A6L5StarR255J229T4Kind0Row606 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row606_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row609_sub : n41SharedS10A6L5StarR255J229T4Kind0Row609 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row609_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row621_sub : n41SharedS10A6L5StarR255J229T4Kind0Row621 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row621_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row624_sub : n41SharedS10A6L5StarR255J229T4Kind0Row624 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row624_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row626_sub : n41SharedS10A6L5StarR255J229T4Kind0Row626 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row626_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row628_sub : n41SharedS10A6L5StarR255J229T4Kind0Row628 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row628_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row630_sub : n41SharedS10A6L5StarR255J229T4Kind0Row630 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row630_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row631_sub : n41SharedS10A6L5StarR255J229T4Kind0Row631 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row631_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row636_sub : n41SharedS10A6L5StarR255J229T4Kind0Row636 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row636_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row638_sub : n41SharedS10A6L5StarR255J229T4Kind0Row638 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row638_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row640_sub : n41SharedS10A6L5StarR255J229T4Kind0Row640 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row640_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row642_sub : n41SharedS10A6L5StarR255J229T4Kind0Row642 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row642_sub
end ProofLab.Erdos1011N41
