import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2129 : Erdos1011Row := ⟨[(48, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2130 : Erdos1011Row := ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2132 : Erdos1011Row := ⟨[(58, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2133 : Erdos1011Row := ⟨[(59, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2135 : Erdos1011Row := ⟨[(69, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2141 : Erdos1011Row := ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2142 : Erdos1011Row := ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2143 : Erdos1011Row := ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2144 : Erdos1011Row := ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2145 : Erdos1011Row := ⟨[(48, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2146 : Erdos1011Row := ⟨[(49, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2149 : Erdos1011Row := ⟨[(59, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk100 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2129,n41SharedS10A6L5StarR127J101T2Kind0Row2130,n41SharedS10A6L5StarR127J101T2Kind0Row2132,n41SharedS10A6L5StarR127J101T2Kind0Row2133,n41SharedS10A6L5StarR127J101T2Kind0Row2135,n41SharedS10A6L5StarR127J101T2Kind0Row2141,n41SharedS10A6L5StarR127J101T2Kind0Row2142,n41SharedS10A6L5StarR127J101T2Kind0Row2143,n41SharedS10A6L5StarR127J101T2Kind0Row2144,n41SharedS10A6L5StarR127J101T2Kind0Row2145,n41SharedS10A6L5StarR127J101T2Kind0Row2146,n41SharedS10A6L5StarR127J101T2Kind0Row2149]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk100_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk100 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2129, 2130, 2132, 2133, 2135, 2141, 2142, 2143, 2144, 2145, 2146, 2149] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk100, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk100_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2129_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2129 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2129_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2130_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2130 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2130_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2132_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2132 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2132_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2133_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2133 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2133_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2135_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2135 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2135_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2141_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2141 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2141_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2142_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2142 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2142_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2143_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2143 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2143_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2144_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2144 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2144_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2145_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2145 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2145_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2146_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2146 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2146_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2149_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2149 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2149_sub
end ProofLab.Erdos1011N41
