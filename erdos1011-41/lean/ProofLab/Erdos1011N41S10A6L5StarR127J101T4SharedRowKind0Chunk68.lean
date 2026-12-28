import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2190 : Erdos1011Row := ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2191 : Erdos1011Row := ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2192 : Erdos1011Row := ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2193 : Erdos1011Row := ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2194 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2195 : Erdos1011Row := ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2197 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2198 : Erdos1011Row := ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2200 : Erdos1011Row := ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2207 : Erdos1011Row := ⟨[(1006, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2208 : Erdos1011Row := ⟨[(13, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2209 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk68 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2190,n41SharedS10A6L5StarR127J101T4Kind0Row2191,n41SharedS10A6L5StarR127J101T4Kind0Row2192,n41SharedS10A6L5StarR127J101T4Kind0Row2193,n41SharedS10A6L5StarR127J101T4Kind0Row2194,n41SharedS10A6L5StarR127J101T4Kind0Row2195,n41SharedS10A6L5StarR127J101T4Kind0Row2197,n41SharedS10A6L5StarR127J101T4Kind0Row2198,n41SharedS10A6L5StarR127J101T4Kind0Row2200,n41SharedS10A6L5StarR127J101T4Kind0Row2207,n41SharedS10A6L5StarR127J101T4Kind0Row2208,n41SharedS10A6L5StarR127J101T4Kind0Row2209]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk68_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk68 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2190, 2191, 2192, 2193, 2194, 2195, 2197, 2198, 2200, 2207, 2208, 2209] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk68, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk68_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2190_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2190 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2190_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2191_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2191 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2191_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2192_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2192 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2192_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2193_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2193 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2193_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2194_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2194 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2194_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2195_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2195 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2195_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2197_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2197 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2197_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2198_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2198 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2198_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2200_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2200 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2200_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2207_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2207 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2207_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2208_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2208 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2208_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2209_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2209 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2209_sub
end ProofLab.Erdos1011N41
