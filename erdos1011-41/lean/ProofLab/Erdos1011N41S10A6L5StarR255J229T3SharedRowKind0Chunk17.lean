import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row611 : Erdos1011Row := ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row619 : Erdos1011Row := ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row621 : Erdos1011Row := ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row624 : Erdos1011Row := ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row626 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row628 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row630 : Erdos1011Row := ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row631 : Erdos1011Row := ⟨[(36, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row633 : Erdos1011Row := ⟨[(68, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row636 : Erdos1011Row := ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row638 : Erdos1011Row := ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row640 : Erdos1011Row := ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk17 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row611,n41SharedS10A6L5StarR255J229T3Kind0Row619,n41SharedS10A6L5StarR255J229T3Kind0Row621,n41SharedS10A6L5StarR255J229T3Kind0Row624,n41SharedS10A6L5StarR255J229T3Kind0Row626,n41SharedS10A6L5StarR255J229T3Kind0Row628,n41SharedS10A6L5StarR255J229T3Kind0Row630,n41SharedS10A6L5StarR255J229T3Kind0Row631,n41SharedS10A6L5StarR255J229T3Kind0Row633,n41SharedS10A6L5StarR255J229T3Kind0Row636,n41SharedS10A6L5StarR255J229T3Kind0Row638,n41SharedS10A6L5StarR255J229T3Kind0Row640]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk17_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [611, 619, 621, 624, 626, 628, 630, 631, 633, 636, 638, 640] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk17, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row611_sub : n41SharedS10A6L5StarR255J229T3Kind0Row611 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row611_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row619_sub : n41SharedS10A6L5StarR255J229T3Kind0Row619 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row619_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row621_sub : n41SharedS10A6L5StarR255J229T3Kind0Row621 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row621_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row624_sub : n41SharedS10A6L5StarR255J229T3Kind0Row624 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row624_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row626_sub : n41SharedS10A6L5StarR255J229T3Kind0Row626 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row626_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row628_sub : n41SharedS10A6L5StarR255J229T3Kind0Row628 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row628_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row630_sub : n41SharedS10A6L5StarR255J229T3Kind0Row630 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row630_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row631_sub : n41SharedS10A6L5StarR255J229T3Kind0Row631 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row631_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row633_sub : n41SharedS10A6L5StarR255J229T3Kind0Row633 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row633_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row636_sub : n41SharedS10A6L5StarR255J229T3Kind0Row636 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row636_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row638_sub : n41SharedS10A6L5StarR255J229T3Kind0Row638 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row638_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row640_sub : n41SharedS10A6L5StarR255J229T3Kind0Row640 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row640_sub
end ProofLab.Erdos1011N41
