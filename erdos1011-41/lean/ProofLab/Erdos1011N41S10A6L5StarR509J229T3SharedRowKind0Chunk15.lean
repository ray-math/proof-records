import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row606 : Erdos1011Row := ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row607 : Erdos1011Row := ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row609 : Erdos1011Row := ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row611 : Erdos1011Row := ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row614 : Erdos1011Row := ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row615 : Erdos1011Row := ⟨[(68, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row619 : Erdos1011Row := ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row621 : Erdos1011Row := ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row622 : Erdos1011Row := ⟨[(68, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row624 : Erdos1011Row := ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row626 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row628 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk15 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row606,n41SharedS10A6L5StarR509J229T3Kind0Row607,n41SharedS10A6L5StarR509J229T3Kind0Row609,n41SharedS10A6L5StarR509J229T3Kind0Row611,n41SharedS10A6L5StarR509J229T3Kind0Row614,n41SharedS10A6L5StarR509J229T3Kind0Row615,n41SharedS10A6L5StarR509J229T3Kind0Row619,n41SharedS10A6L5StarR509J229T3Kind0Row621,n41SharedS10A6L5StarR509J229T3Kind0Row622,n41SharedS10A6L5StarR509J229T3Kind0Row624,n41SharedS10A6L5StarR509J229T3Kind0Row626,n41SharedS10A6L5StarR509J229T3Kind0Row628]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk15_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk15 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [606, 607, 609, 611, 614, 615, 619, 621, 622, 624, 626, 628] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk15, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row606_sub : n41SharedS10A6L5StarR509J229T3Kind0Row606 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row606_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row607_sub : n41SharedS10A6L5StarR509J229T3Kind0Row607 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row607_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row609_sub : n41SharedS10A6L5StarR509J229T3Kind0Row609 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row609_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row611_sub : n41SharedS10A6L5StarR509J229T3Kind0Row611 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row611_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row614_sub : n41SharedS10A6L5StarR509J229T3Kind0Row614 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row614_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row615_sub : n41SharedS10A6L5StarR509J229T3Kind0Row615 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row615_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row619_sub : n41SharedS10A6L5StarR509J229T3Kind0Row619 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row619_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row621_sub : n41SharedS10A6L5StarR509J229T3Kind0Row621 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row621_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row622_sub : n41SharedS10A6L5StarR509J229T3Kind0Row622 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row622_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row624_sub : n41SharedS10A6L5StarR509J229T3Kind0Row624 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row624_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row626_sub : n41SharedS10A6L5StarR509J229T3Kind0Row626 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row626_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row628_sub : n41SharedS10A6L5StarR509J229T3Kind0Row628 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row628_sub
end ProofLab.Erdos1011N41
