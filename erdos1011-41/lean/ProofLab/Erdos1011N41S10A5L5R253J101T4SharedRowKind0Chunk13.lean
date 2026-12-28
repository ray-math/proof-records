import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row544 : Erdos1011Row := ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row548 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row549 : Erdos1011Row := ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row550 : Erdos1011Row := ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row553 : Erdos1011Row := ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row554 : Erdos1011Row := ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row559 : Erdos1011Row := ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row560 : Erdos1011Row := ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row572 : Erdos1011Row := ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row573 : Erdos1011Row := ⟨[(25, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row574 : Erdos1011Row := ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row575 : Erdos1011Row := ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row544,n41SharedS10A5L5R253J101T4Kind0Row548,n41SharedS10A5L5R253J101T4Kind0Row549,n41SharedS10A5L5R253J101T4Kind0Row550,n41SharedS10A5L5R253J101T4Kind0Row553,n41SharedS10A5L5R253J101T4Kind0Row554,n41SharedS10A5L5R253J101T4Kind0Row559,n41SharedS10A5L5R253J101T4Kind0Row560,n41SharedS10A5L5R253J101T4Kind0Row572,n41SharedS10A5L5R253J101T4Kind0Row573,n41SharedS10A5L5R253J101T4Kind0Row574,n41SharedS10A5L5R253J101T4Kind0Row575]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk13_eq : n41SharedS10A5L5R253J101T4Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [544, 548, 549, 550, 553, 554, 559, 560, 572, 573, 574, 575] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk13, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row544_sub : n41SharedS10A5L5R253J101T4Kind0Row544 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row544_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row548_sub : n41SharedS10A5L5R253J101T4Kind0Row548 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row548_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row549_sub : n41SharedS10A5L5R253J101T4Kind0Row549 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row549_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row550_sub : n41SharedS10A5L5R253J101T4Kind0Row550 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row550_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row553_sub : n41SharedS10A5L5R253J101T4Kind0Row553 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row553_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row554_sub : n41SharedS10A5L5R253J101T4Kind0Row554 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row554_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row559_sub : n41SharedS10A5L5R253J101T4Kind0Row559 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row559_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row560_sub : n41SharedS10A5L5R253J101T4Kind0Row560 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row560_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row572_sub : n41SharedS10A5L5R253J101T4Kind0Row572 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row572_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row573_sub : n41SharedS10A5L5R253J101T4Kind0Row573 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row573_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row574_sub : n41SharedS10A5L5R253J101T4Kind0Row574 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row574_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row575_sub : n41SharedS10A5L5R253J101T4Kind0Row575 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row575_sub
end ProofLab.Erdos1011N41
