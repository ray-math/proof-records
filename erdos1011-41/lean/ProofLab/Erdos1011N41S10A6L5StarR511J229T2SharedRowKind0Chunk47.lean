import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1929 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1937 : Erdos1011Row := ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1945 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1948 : Erdos1011Row := ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1954 : Erdos1011Row := ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1957 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1961 : Erdos1011Row := ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1963 : Erdos1011Row := ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1965 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1968 : Erdos1011Row := ⟨[(68, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1973 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1976 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk47 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1929,n41SharedS10A6L5StarR511J229T2Kind0Row1937,n41SharedS10A6L5StarR511J229T2Kind0Row1945,n41SharedS10A6L5StarR511J229T2Kind0Row1948,n41SharedS10A6L5StarR511J229T2Kind0Row1954,n41SharedS10A6L5StarR511J229T2Kind0Row1957,n41SharedS10A6L5StarR511J229T2Kind0Row1961,n41SharedS10A6L5StarR511J229T2Kind0Row1963,n41SharedS10A6L5StarR511J229T2Kind0Row1965,n41SharedS10A6L5StarR511J229T2Kind0Row1968,n41SharedS10A6L5StarR511J229T2Kind0Row1973,n41SharedS10A6L5StarR511J229T2Kind0Row1976]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk47_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1929, 1937, 1945, 1948, 1954, 1957, 1961, 1963, 1965, 1968, 1973, 1976] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk47, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk47_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1929_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1929 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1929_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1937_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1937 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1937_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1945_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1945 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1945_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1948_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1948 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1948_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1954_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1954 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1954_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1957_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1957 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1957_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1961_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1961 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1961_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1963_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1963 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1963_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1965_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1965 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1965_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1968_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1968 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1968_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1973_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1973 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1973_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1976_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1976 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1976_sub
end ProofLab.Erdos1011N41
