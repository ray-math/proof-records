import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1924 : Erdos1011Row := ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1929 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1938 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1945 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1946 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1948 : Erdos1011Row := ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1949 : Erdos1011Row := ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1951 : Erdos1011Row := ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1954 : Erdos1011Row := ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1957 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1958 : Erdos1011Row := ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1961 : Erdos1011Row := ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk58 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1924,n41SharedS10A6L5StarR255J229T4Kind0Row1929,n41SharedS10A6L5StarR255J229T4Kind0Row1938,n41SharedS10A6L5StarR255J229T4Kind0Row1945,n41SharedS10A6L5StarR255J229T4Kind0Row1946,n41SharedS10A6L5StarR255J229T4Kind0Row1948,n41SharedS10A6L5StarR255J229T4Kind0Row1949,n41SharedS10A6L5StarR255J229T4Kind0Row1951,n41SharedS10A6L5StarR255J229T4Kind0Row1954,n41SharedS10A6L5StarR255J229T4Kind0Row1957,n41SharedS10A6L5StarR255J229T4Kind0Row1958,n41SharedS10A6L5StarR255J229T4Kind0Row1961]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk58_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk58 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1924, 1929, 1938, 1945, 1946, 1948, 1949, 1951, 1954, 1957, 1958, 1961] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk58, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk58_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1924_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1924 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1924_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1929_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1929 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1929_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1938_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1938 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1938_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1945_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1945 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1945_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1946_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1946 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1946_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1948_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1948 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1948_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1949_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1949 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1949_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1951_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1951 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1951_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1954_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1954 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1954_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1957_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1957 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1957_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1958_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1958 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1958_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1961_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1961 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1961_sub
end ProofLab.Erdos1011N41
