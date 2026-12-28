import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2207 : Erdos1011Row := ⟨[(1006, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2208 : Erdos1011Row := ⟨[(13, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2209 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2210 : Erdos1011Row := ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2211 : Erdos1011Row := ⟨[(19, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2212 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2213 : Erdos1011Row := ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2214 : Erdos1011Row := ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2215 : Erdos1011Row := ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2216 : Erdos1011Row := ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2217 : Erdos1011Row := ⟨[(89, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2219 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk104 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2207,n41SharedS10A6L5StarR127J101T2Kind0Row2208,n41SharedS10A6L5StarR127J101T2Kind0Row2209,n41SharedS10A6L5StarR127J101T2Kind0Row2210,n41SharedS10A6L5StarR127J101T2Kind0Row2211,n41SharedS10A6L5StarR127J101T2Kind0Row2212,n41SharedS10A6L5StarR127J101T2Kind0Row2213,n41SharedS10A6L5StarR127J101T2Kind0Row2214,n41SharedS10A6L5StarR127J101T2Kind0Row2215,n41SharedS10A6L5StarR127J101T2Kind0Row2216,n41SharedS10A6L5StarR127J101T2Kind0Row2217,n41SharedS10A6L5StarR127J101T2Kind0Row2219]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk104_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk104 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2219] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk104, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk104_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2207_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2207 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2207_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2208_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2208 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2208_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2209_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2209 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2209_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2210_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2210 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2210_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2211_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2211 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2211_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2212_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2212 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2212_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2213_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2213 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2213_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2214_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2214 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2214_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2215_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2215 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2215_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2216_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2216 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2216_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2217_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2217 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2217_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2219_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2219 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2219_sub
end ProofLab.Erdos1011N41
