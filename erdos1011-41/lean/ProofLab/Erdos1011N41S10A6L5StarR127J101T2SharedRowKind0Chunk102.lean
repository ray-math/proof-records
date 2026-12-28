import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2168 : Erdos1011Row := ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2169 : Erdos1011Row := ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2170 : Erdos1011Row := ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2172 : Erdos1011Row := ⟨[(27, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2173 : Erdos1011Row := ⟨[(28, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2174 : Erdos1011Row := ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2180 : Erdos1011Row := ⟨[(7, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2181 : Erdos1011Row := ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2182 : Erdos1011Row := ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2183 : Erdos1011Row := ⟨[(27, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2184 : Erdos1011Row := ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2185 : Erdos1011Row := ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk102 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2168,n41SharedS10A6L5StarR127J101T2Kind0Row2169,n41SharedS10A6L5StarR127J101T2Kind0Row2170,n41SharedS10A6L5StarR127J101T2Kind0Row2172,n41SharedS10A6L5StarR127J101T2Kind0Row2173,n41SharedS10A6L5StarR127J101T2Kind0Row2174,n41SharedS10A6L5StarR127J101T2Kind0Row2180,n41SharedS10A6L5StarR127J101T2Kind0Row2181,n41SharedS10A6L5StarR127J101T2Kind0Row2182,n41SharedS10A6L5StarR127J101T2Kind0Row2183,n41SharedS10A6L5StarR127J101T2Kind0Row2184,n41SharedS10A6L5StarR127J101T2Kind0Row2185]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk102_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk102 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2168, 2169, 2170, 2172, 2173, 2174, 2180, 2181, 2182, 2183, 2184, 2185] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk102, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk102_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2168_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2168 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2168_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2169_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2169 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2169_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2170_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2170 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2170_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2172_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2172 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2172_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2173_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2173 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2173_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2174_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2174 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2174_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2180_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2180 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2180_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2181_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2181 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2181_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2182_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2182 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2182_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2183_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2183 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2183_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2184_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2184 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2184_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2185_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2185 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2185_sub
end ProofLab.Erdos1011N41
