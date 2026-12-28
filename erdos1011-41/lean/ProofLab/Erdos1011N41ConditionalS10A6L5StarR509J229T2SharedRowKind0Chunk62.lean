import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1968 : Erdos1011Row := ⟨[(68, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1973 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1976 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1978 : Erdos1011Row := ⟨[(39, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1979 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1983 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1984 : Erdos1011Row := ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1985 : Erdos1011Row := ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1986 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1991 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1994 : Erdos1011Row := ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1995 : Erdos1011Row := ⟨[(48, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1968,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1973,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1976,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1978,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1979,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1983,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1984,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1985,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1986,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1991,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1994,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1995]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1968, 1973, 1976, 1978, 1979, 1983, 1984, 1985, 1986, 1991, 1994, 1995] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1968_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1968 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1968_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1973_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1973 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1973_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1976_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1976 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1976_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1978_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1978 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1978_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1979_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1979 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1979_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1983_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1983 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1983_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1984_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1984 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1984_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1985_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1985 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1985_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1986_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1986 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1986_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1991_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1991 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1991_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1994_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1994 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1994_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1995_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1995 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1995_sub
end ProofLab.Erdos1011N41
