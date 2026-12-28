import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row668 : Erdos1011Row := ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row671 : Erdos1011Row := ⟨[(58, (1 : Int)), (452, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row676 : Erdos1011Row := ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row678 : Erdos1011Row := ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row679 : Erdos1011Row := ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row681 : Erdos1011Row := ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row682 : Erdos1011Row := ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row685 : Erdos1011Row := ⟨[(58, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row686 : Erdos1011Row := ⟨[(68, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row690 : Erdos1011Row := ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row692 : Erdos1011Row := ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row693 : Erdos1011Row := ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk27 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row668,n41SharedS10A5L5R127J101T3Kind0Row671,n41SharedS10A5L5R127J101T3Kind0Row676,n41SharedS10A5L5R127J101T3Kind0Row678,n41SharedS10A5L5R127J101T3Kind0Row679,n41SharedS10A5L5R127J101T3Kind0Row681,n41SharedS10A5L5R127J101T3Kind0Row682,n41SharedS10A5L5R127J101T3Kind0Row685,n41SharedS10A5L5R127J101T3Kind0Row686,n41SharedS10A5L5R127J101T3Kind0Row690,n41SharedS10A5L5R127J101T3Kind0Row692,n41SharedS10A5L5R127J101T3Kind0Row693]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk27_eq : n41SharedS10A5L5R127J101T3Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [668, 671, 676, 678, 679, 681, 682, 685, 686, 690, 692, 693] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk27_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk27, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk27_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row668_sub : n41SharedS10A5L5R127J101T3Kind0Row668 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row668_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row671_sub : n41SharedS10A5L5R127J101T3Kind0Row671 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row671_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row676_sub : n41SharedS10A5L5R127J101T3Kind0Row676 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row676_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row678_sub : n41SharedS10A5L5R127J101T3Kind0Row678 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row678_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row679_sub : n41SharedS10A5L5R127J101T3Kind0Row679 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row679_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row681_sub : n41SharedS10A5L5R127J101T3Kind0Row681 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row681_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row682_sub : n41SharedS10A5L5R127J101T3Kind0Row682 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row682_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row685_sub : n41SharedS10A5L5R127J101T3Kind0Row685 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row685_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row686_sub : n41SharedS10A5L5R127J101T3Kind0Row686 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row686_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row690_sub : n41SharedS10A5L5R127J101T3Kind0Row690 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row690_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row692_sub : n41SharedS10A5L5R127J101T3Kind0Row692 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row692_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row693_sub : n41SharedS10A5L5R127J101T3Kind0Row693 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row693_sub
end ProofLab.Erdos1011N41
