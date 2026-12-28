import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2108 : Erdos1011Row := ⟨[(69, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2111 : Erdos1011Row := ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2112 : Erdos1011Row := ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2113 : Erdos1011Row := ⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2114 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2117 : Erdos1011Row := ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2119 : Erdos1011Row := ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2122 : Erdos1011Row := ⟨[(14, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2123 : Erdos1011Row := ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2124 : Erdos1011Row := ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2127 : Erdos1011Row := ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2128 : Erdos1011Row := ⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk99 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2108,n41SharedS10A6L5StarR127J101T2Kind0Row2111,n41SharedS10A6L5StarR127J101T2Kind0Row2112,n41SharedS10A6L5StarR127J101T2Kind0Row2113,n41SharedS10A6L5StarR127J101T2Kind0Row2114,n41SharedS10A6L5StarR127J101T2Kind0Row2117,n41SharedS10A6L5StarR127J101T2Kind0Row2119,n41SharedS10A6L5StarR127J101T2Kind0Row2122,n41SharedS10A6L5StarR127J101T2Kind0Row2123,n41SharedS10A6L5StarR127J101T2Kind0Row2124,n41SharedS10A6L5StarR127J101T2Kind0Row2127,n41SharedS10A6L5StarR127J101T2Kind0Row2128]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk99_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk99 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2108, 2111, 2112, 2113, 2114, 2117, 2119, 2122, 2123, 2124, 2127, 2128] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk99, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk99_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2108_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2108 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2108_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2111_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2111 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2111_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2112_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2112 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2112_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2113_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2113 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2113_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2114_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2114 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2114_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2117_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2117 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2117_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2119_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2119 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2119_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2122_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2122 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2122_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2123_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2123 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2123_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2124_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2124 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2124_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2127_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2127 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2127_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2128_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2128 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2128_sub
end ProofLab.Erdos1011N41
