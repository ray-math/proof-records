import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row659 : Erdos1011Row := ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row660 : Erdos1011Row := ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row666 : Erdos1011Row := ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row667 : Erdos1011Row := ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row676 : Erdos1011Row := ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row678 : Erdos1011Row := ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row679 : Erdos1011Row := ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row681 : Erdos1011Row := ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row682 : Erdos1011Row := ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row690 : Erdos1011Row := ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row692 : Erdos1011Row := ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row693 : Erdos1011Row := ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row659,n41SharedS10A5L5R127J101T2Kind0Row660,n41SharedS10A5L5R127J101T2Kind0Row666,n41SharedS10A5L5R127J101T2Kind0Row667,n41SharedS10A5L5R127J101T2Kind0Row676,n41SharedS10A5L5R127J101T2Kind0Row678,n41SharedS10A5L5R127J101T2Kind0Row679,n41SharedS10A5L5R127J101T2Kind0Row681,n41SharedS10A5L5R127J101T2Kind0Row682,n41SharedS10A5L5R127J101T2Kind0Row690,n41SharedS10A5L5R127J101T2Kind0Row692,n41SharedS10A5L5R127J101T2Kind0Row693]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk21_eq : n41SharedS10A5L5R127J101T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [659, 660, 666, 667, 676, 678, 679, 681, 682, 690, 692, 693] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk21, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row659_sub : n41SharedS10A5L5R127J101T2Kind0Row659 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row659_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row660_sub : n41SharedS10A5L5R127J101T2Kind0Row660 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row660_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row666_sub : n41SharedS10A5L5R127J101T2Kind0Row666 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row666_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row667_sub : n41SharedS10A5L5R127J101T2Kind0Row667 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row667_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row676_sub : n41SharedS10A5L5R127J101T2Kind0Row676 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row676_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row678_sub : n41SharedS10A5L5R127J101T2Kind0Row678 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row678_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row679_sub : n41SharedS10A5L5R127J101T2Kind0Row679 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row679_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row681_sub : n41SharedS10A5L5R127J101T2Kind0Row681 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row681_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row682_sub : n41SharedS10A5L5R127J101T2Kind0Row682 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row682_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row690_sub : n41SharedS10A5L5R127J101T2Kind0Row690 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row690_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row692_sub : n41SharedS10A5L5R127J101T2Kind0Row692 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row692_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row693_sub : n41SharedS10A5L5R127J101T2Kind0Row693 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row693_sub
end ProofLab.Erdos1011N41
