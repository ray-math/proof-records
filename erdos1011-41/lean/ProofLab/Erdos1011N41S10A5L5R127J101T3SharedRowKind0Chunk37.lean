import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row908 : Erdos1011Row := ⟨[(45, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row909 : Erdos1011Row := ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row910 : Erdos1011Row := ⟨[(48, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row911 : Erdos1011Row := ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row912 : Erdos1011Row := ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row916 : Erdos1011Row := ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row920 : Erdos1011Row := ⟨[(7, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row921 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row922 : Erdos1011Row := ⟨[(67, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row923 : Erdos1011Row := ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row926 : Erdos1011Row := ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row929 : Erdos1011Row := ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk37 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row908,n41SharedS10A5L5R127J101T3Kind0Row909,n41SharedS10A5L5R127J101T3Kind0Row910,n41SharedS10A5L5R127J101T3Kind0Row911,n41SharedS10A5L5R127J101T3Kind0Row912,n41SharedS10A5L5R127J101T3Kind0Row916,n41SharedS10A5L5R127J101T3Kind0Row920,n41SharedS10A5L5R127J101T3Kind0Row921,n41SharedS10A5L5R127J101T3Kind0Row922,n41SharedS10A5L5R127J101T3Kind0Row923,n41SharedS10A5L5R127J101T3Kind0Row926,n41SharedS10A5L5R127J101T3Kind0Row929]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk37_eq : n41SharedS10A5L5R127J101T3Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [908, 909, 910, 911, 912, 916, 920, 921, 922, 923, 926, 929] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk37_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk37, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk37_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row908_sub : n41SharedS10A5L5R127J101T3Kind0Row908 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row908_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row909_sub : n41SharedS10A5L5R127J101T3Kind0Row909 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row909_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row910_sub : n41SharedS10A5L5R127J101T3Kind0Row910 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row910_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row911_sub : n41SharedS10A5L5R127J101T3Kind0Row911 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row911_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row912_sub : n41SharedS10A5L5R127J101T3Kind0Row912 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row912_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row916_sub : n41SharedS10A5L5R127J101T3Kind0Row916 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row916_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row920_sub : n41SharedS10A5L5R127J101T3Kind0Row920 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row920_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row921_sub : n41SharedS10A5L5R127J101T3Kind0Row921 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row921_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row922_sub : n41SharedS10A5L5R127J101T3Kind0Row922 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row922_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row923_sub : n41SharedS10A5L5R127J101T3Kind0Row923 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row923_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row926_sub : n41SharedS10A5L5R127J101T3Kind0Row926 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row926_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row929_sub : n41SharedS10A5L5R127J101T3Kind0Row929 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row929_sub
end ProofLab.Erdos1011N41
