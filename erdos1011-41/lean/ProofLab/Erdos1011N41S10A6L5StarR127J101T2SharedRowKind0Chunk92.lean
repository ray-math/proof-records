import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1967 : Erdos1011Row := ⟨[(39, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1968 : Erdos1011Row := ⟨[(68, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1969 : Erdos1011Row := ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1973 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1976 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1978 : Erdos1011Row := ⟨[(39, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1980 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1982 : Erdos1011Row := ⟨[(948, (1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1983 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1984 : Erdos1011Row := ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1985 : Erdos1011Row := ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1986 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk92 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1967,n41SharedS10A6L5StarR127J101T2Kind0Row1968,n41SharedS10A6L5StarR127J101T2Kind0Row1969,n41SharedS10A6L5StarR127J101T2Kind0Row1973,n41SharedS10A6L5StarR127J101T2Kind0Row1976,n41SharedS10A6L5StarR127J101T2Kind0Row1978,n41SharedS10A6L5StarR127J101T2Kind0Row1980,n41SharedS10A6L5StarR127J101T2Kind0Row1982,n41SharedS10A6L5StarR127J101T2Kind0Row1983,n41SharedS10A6L5StarR127J101T2Kind0Row1984,n41SharedS10A6L5StarR127J101T2Kind0Row1985,n41SharedS10A6L5StarR127J101T2Kind0Row1986]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk92_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk92 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1967, 1968, 1969, 1973, 1976, 1978, 1980, 1982, 1983, 1984, 1985, 1986] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk92, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk92_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1967_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1967 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1967_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1968_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1968 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1968_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1969_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1969 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1969_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1973_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1973 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1973_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1976_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1976 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1976_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1978_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1978 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1978_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1980_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1980 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1980_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1982_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1982 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1982_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1983_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1983 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1983_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1984_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1984 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1984_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1985_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1985 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1985_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1986_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1986 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk92_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1986_sub
end ProofLab.Erdos1011N41
