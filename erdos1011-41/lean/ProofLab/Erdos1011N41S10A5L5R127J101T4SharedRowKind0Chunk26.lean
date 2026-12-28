import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row683 : Erdos1011Row := ⟨[(18, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row685 : Erdos1011Row := ⟨[(58, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row686 : Erdos1011Row := ⟨[(68, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row690 : Erdos1011Row := ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row692 : Erdos1011Row := ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row693 : Erdos1011Row := ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row698 : Erdos1011Row := ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row701 : Erdos1011Row := ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row703 : Erdos1011Row := ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row704 : Erdos1011Row := ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row706 : Erdos1011Row := ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row707 : Erdos1011Row := ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk26 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row683,n41SharedS10A5L5R127J101T4Kind0Row685,n41SharedS10A5L5R127J101T4Kind0Row686,n41SharedS10A5L5R127J101T4Kind0Row690,n41SharedS10A5L5R127J101T4Kind0Row692,n41SharedS10A5L5R127J101T4Kind0Row693,n41SharedS10A5L5R127J101T4Kind0Row698,n41SharedS10A5L5R127J101T4Kind0Row701,n41SharedS10A5L5R127J101T4Kind0Row703,n41SharedS10A5L5R127J101T4Kind0Row704,n41SharedS10A5L5R127J101T4Kind0Row706,n41SharedS10A5L5R127J101T4Kind0Row707]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk26_eq : n41SharedS10A5L5R127J101T4Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [683, 685, 686, 690, 692, 693, 698, 701, 703, 704, 706, 707] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk26_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk26, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk26_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row683_sub : n41SharedS10A5L5R127J101T4Kind0Row683 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row683_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row685_sub : n41SharedS10A5L5R127J101T4Kind0Row685 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row685_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row686_sub : n41SharedS10A5L5R127J101T4Kind0Row686 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row686_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row690_sub : n41SharedS10A5L5R127J101T4Kind0Row690 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row690_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row692_sub : n41SharedS10A5L5R127J101T4Kind0Row692 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row692_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row693_sub : n41SharedS10A5L5R127J101T4Kind0Row693 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row693_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row698_sub : n41SharedS10A5L5R127J101T4Kind0Row698 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row698_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row701_sub : n41SharedS10A5L5R127J101T4Kind0Row701 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row701_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row703_sub : n41SharedS10A5L5R127J101T4Kind0Row703 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row703_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row704_sub : n41SharedS10A5L5R127J101T4Kind0Row704 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row704_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row706_sub : n41SharedS10A5L5R127J101T4Kind0Row706 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row706_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row707_sub : n41SharedS10A5L5R127J101T4Kind0Row707 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row707_sub
end ProofLab.Erdos1011N41
