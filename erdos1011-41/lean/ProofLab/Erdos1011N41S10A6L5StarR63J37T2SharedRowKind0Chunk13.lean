import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row1934 : Erdos1011Row := ⟨[(89, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1944 : Erdos1011Row := ⟨[(6, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1945 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1946 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1954 : Erdos1011Row := ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1955 : Erdos1011Row := ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1956 : Erdos1011Row := ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1957 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1958 : Erdos1011Row := ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1959 : Erdos1011Row := ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1983 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1984 : Erdos1011Row := ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row1934,n41SharedS10A6L5StarR63J37T2Kind0Row1944,n41SharedS10A6L5StarR63J37T2Kind0Row1945,n41SharedS10A6L5StarR63J37T2Kind0Row1946,n41SharedS10A6L5StarR63J37T2Kind0Row1954,n41SharedS10A6L5StarR63J37T2Kind0Row1955,n41SharedS10A6L5StarR63J37T2Kind0Row1956,n41SharedS10A6L5StarR63J37T2Kind0Row1957,n41SharedS10A6L5StarR63J37T2Kind0Row1958,n41SharedS10A6L5StarR63J37T2Kind0Row1959,n41SharedS10A6L5StarR63J37T2Kind0Row1983,n41SharedS10A6L5StarR63J37T2Kind0Row1984]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk13_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [1934, 1944, 1945, 1946, 1954, 1955, 1956, 1957, 1958, 1959, 1983, 1984] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk13, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1934_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1934 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1934_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1944_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1944 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1944_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1945_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1945 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1945_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1946_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1946 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1946_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1954_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1954 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1954_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1955_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1955 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1955_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1956_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1956 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1956_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1957_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1957 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1957_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1958_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1958 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1958_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1959_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1959 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1959_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1983_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1983 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1983_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1984_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1984 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1984_sub
end ProofLab.Erdos1011N41
