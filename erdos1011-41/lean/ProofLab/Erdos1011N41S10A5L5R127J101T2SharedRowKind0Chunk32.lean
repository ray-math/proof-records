import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row964 : Erdos1011Row := ⟨[(38, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row965 : Erdos1011Row := ⟨[(67, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row970 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row973 : Erdos1011Row := ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row974 : Erdos1011Row := ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row975 : Erdos1011Row := ⟨[(38, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row980 : Erdos1011Row := ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row981 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row982 : Erdos1011Row := ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row983 : Erdos1011Row := ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row987 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row988 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk32 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row964,n41SharedS10A5L5R127J101T2Kind0Row965,n41SharedS10A5L5R127J101T2Kind0Row970,n41SharedS10A5L5R127J101T2Kind0Row973,n41SharedS10A5L5R127J101T2Kind0Row974,n41SharedS10A5L5R127J101T2Kind0Row975,n41SharedS10A5L5R127J101T2Kind0Row980,n41SharedS10A5L5R127J101T2Kind0Row981,n41SharedS10A5L5R127J101T2Kind0Row982,n41SharedS10A5L5R127J101T2Kind0Row983,n41SharedS10A5L5R127J101T2Kind0Row987,n41SharedS10A5L5R127J101T2Kind0Row988]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk32_eq : n41SharedS10A5L5R127J101T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [964, 965, 970, 973, 974, 975, 980, 981, 982, 983, 987, 988] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk32_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk32, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk32_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row964_sub : n41SharedS10A5L5R127J101T2Kind0Row964 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row964_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row965_sub : n41SharedS10A5L5R127J101T2Kind0Row965 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row965_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row970_sub : n41SharedS10A5L5R127J101T2Kind0Row970 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row970_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row973_sub : n41SharedS10A5L5R127J101T2Kind0Row973 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row973_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row974_sub : n41SharedS10A5L5R127J101T2Kind0Row974 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row974_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row975_sub : n41SharedS10A5L5R127J101T2Kind0Row975 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row975_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row980_sub : n41SharedS10A5L5R127J101T2Kind0Row980 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row980_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row981_sub : n41SharedS10A5L5R127J101T2Kind0Row981 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row981_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row982_sub : n41SharedS10A5L5R127J101T2Kind0Row982 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row982_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row983_sub : n41SharedS10A5L5R127J101T2Kind0Row983 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row983_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row987_sub : n41SharedS10A5L5R127J101T2Kind0Row987 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row987_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row988_sub : n41SharedS10A5L5R127J101T2Kind0Row988 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row988_sub
end ProofLab.Erdos1011N41
