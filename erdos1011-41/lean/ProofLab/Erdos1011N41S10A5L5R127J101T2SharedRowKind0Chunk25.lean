import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row786 : Erdos1011Row := ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row787 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row789 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row792 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row793 : Erdos1011Row := ⟨[(38, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row795 : Erdos1011Row := ⟨[(494, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row796 : Erdos1011Row := ⟨[(13, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row803 : Erdos1011Row := ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row804 : Erdos1011Row := ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row805 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row815 : Erdos1011Row := ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row817 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row786,n41SharedS10A5L5R127J101T2Kind0Row787,n41SharedS10A5L5R127J101T2Kind0Row789,n41SharedS10A5L5R127J101T2Kind0Row792,n41SharedS10A5L5R127J101T2Kind0Row793,n41SharedS10A5L5R127J101T2Kind0Row795,n41SharedS10A5L5R127J101T2Kind0Row796,n41SharedS10A5L5R127J101T2Kind0Row803,n41SharedS10A5L5R127J101T2Kind0Row804,n41SharedS10A5L5R127J101T2Kind0Row805,n41SharedS10A5L5R127J101T2Kind0Row815,n41SharedS10A5L5R127J101T2Kind0Row817]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk25_eq : n41SharedS10A5L5R127J101T2Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [786, 787, 789, 792, 793, 795, 796, 803, 804, 805, 815, 817] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk25, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row786_sub : n41SharedS10A5L5R127J101T2Kind0Row786 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row786_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row787_sub : n41SharedS10A5L5R127J101T2Kind0Row787 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row787_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row789_sub : n41SharedS10A5L5R127J101T2Kind0Row789 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row789_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row792_sub : n41SharedS10A5L5R127J101T2Kind0Row792 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row792_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row793_sub : n41SharedS10A5L5R127J101T2Kind0Row793 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row793_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row795_sub : n41SharedS10A5L5R127J101T2Kind0Row795 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row795_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row796_sub : n41SharedS10A5L5R127J101T2Kind0Row796 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row796_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row803_sub : n41SharedS10A5L5R127J101T2Kind0Row803 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row803_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row804_sub : n41SharedS10A5L5R127J101T2Kind0Row804 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row804_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row805_sub : n41SharedS10A5L5R127J101T2Kind0Row805 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row805_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row815_sub : n41SharedS10A5L5R127J101T2Kind0Row815 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row815_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row817_sub : n41SharedS10A5L5R127J101T2Kind0Row817 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row817_sub
end ProofLab.Erdos1011N41
