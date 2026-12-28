import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row624 : Erdos1011Row := ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row625 : Erdos1011Row := ⟨[(68, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row629 : Erdos1011Row := ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row631 : Erdos1011Row := ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row632 : Erdos1011Row := ⟨[(68, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row634 : Erdos1011Row := ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row636 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row638 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row640 : Erdos1011Row := ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row641 : Erdos1011Row := ⟨[(36, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row643 : Erdos1011Row := ⟨[(68, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row646 : Erdos1011Row := ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row624,n41SharedS10A5L5R127J101T3Kind0Row625,n41SharedS10A5L5R127J101T3Kind0Row629,n41SharedS10A5L5R127J101T3Kind0Row631,n41SharedS10A5L5R127J101T3Kind0Row632,n41SharedS10A5L5R127J101T3Kind0Row634,n41SharedS10A5L5R127J101T3Kind0Row636,n41SharedS10A5L5R127J101T3Kind0Row638,n41SharedS10A5L5R127J101T3Kind0Row640,n41SharedS10A5L5R127J101T3Kind0Row641,n41SharedS10A5L5R127J101T3Kind0Row643,n41SharedS10A5L5R127J101T3Kind0Row646]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk25_eq : n41SharedS10A5L5R127J101T3Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [624, 625, 629, 631, 632, 634, 636, 638, 640, 641, 643, 646] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk25, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row624_sub : n41SharedS10A5L5R127J101T3Kind0Row624 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row624_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row625_sub : n41SharedS10A5L5R127J101T3Kind0Row625 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row625_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row629_sub : n41SharedS10A5L5R127J101T3Kind0Row629 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row629_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row631_sub : n41SharedS10A5L5R127J101T3Kind0Row631 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row631_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row632_sub : n41SharedS10A5L5R127J101T3Kind0Row632 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row632_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row634_sub : n41SharedS10A5L5R127J101T3Kind0Row634 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row634_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row636_sub : n41SharedS10A5L5R127J101T3Kind0Row636 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row636_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row638_sub : n41SharedS10A5L5R127J101T3Kind0Row638 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row638_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row640_sub : n41SharedS10A5L5R127J101T3Kind0Row640 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row640_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row641_sub : n41SharedS10A5L5R127J101T3Kind0Row641 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row641_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row643_sub : n41SharedS10A5L5R127J101T3Kind0Row643 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row643_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row646_sub : n41SharedS10A5L5R127J101T3Kind0Row646 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row646_sub
end ProofLab.Erdos1011N41
