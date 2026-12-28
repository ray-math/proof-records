import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1932 : Erdos1011Row := ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1937 : Erdos1011Row := ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1939 : Erdos1011Row := ⟨[(68, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1945 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1950 : Erdos1011Row := ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1954 : Erdos1011Row := ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1956 : Erdos1011Row := ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1957 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1961 : Erdos1011Row := ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1963 : Erdos1011Row := ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1965 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1967 : Erdos1011Row := ⟨[(39, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1932,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1937,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1939,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1945,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1950,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1954,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1956,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1957,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1961,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1963,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1965,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1967]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1932, 1937, 1939, 1945, 1950, 1954, 1956, 1957, 1961, 1963, 1965, 1967] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1932_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1932 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1932_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1937_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1937 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1937_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1939_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1939 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1939_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1945_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1945 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1945_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1950_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1950 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1950_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1954_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1954 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1954_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1956_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1956 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1956_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1957_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1957 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1957_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1961_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1961 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1961_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1963_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1963 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1963_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1965_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1965 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1965_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1967_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1967 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1967_sub
end ProofLab.Erdos1011N41
