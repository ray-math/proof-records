import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2030 : Erdos1011Row := ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2031 : Erdos1011Row := ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2035 : Erdos1011Row := ⟨[(58, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2043 : Erdos1011Row := ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2046 : Erdos1011Row := ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2055 : Erdos1011Row := ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2056 : Erdos1011Row := ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2059 : Erdos1011Row := ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2060 : Erdos1011Row := ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2062 : Erdos1011Row := ⟨[(58, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2063 : Erdos1011Row := ⟨[(59, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2064 : Erdos1011Row := ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk49 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2030,n41SharedS10A6L5StarR511J229T2Kind0Row2031,n41SharedS10A6L5StarR511J229T2Kind0Row2035,n41SharedS10A6L5StarR511J229T2Kind0Row2043,n41SharedS10A6L5StarR511J229T2Kind0Row2046,n41SharedS10A6L5StarR511J229T2Kind0Row2055,n41SharedS10A6L5StarR511J229T2Kind0Row2056,n41SharedS10A6L5StarR511J229T2Kind0Row2059,n41SharedS10A6L5StarR511J229T2Kind0Row2060,n41SharedS10A6L5StarR511J229T2Kind0Row2062,n41SharedS10A6L5StarR511J229T2Kind0Row2063,n41SharedS10A6L5StarR511J229T2Kind0Row2064]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk49_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2030, 2031, 2035, 2043, 2046, 2055, 2056, 2059, 2060, 2062, 2063, 2064] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk49, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk49_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2030_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2030 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2030_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2031_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2031 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2031_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2035_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2035 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2035_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2043_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2043 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2043_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2046_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2046 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2046_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2055_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2055 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2055_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2056_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2056 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2056_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2059_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2059 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2059_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2060_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2060 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2060_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2062_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2062 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2062_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2063_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2063 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2063_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2064_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2064 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2064_sub
end ProofLab.Erdos1011N41
