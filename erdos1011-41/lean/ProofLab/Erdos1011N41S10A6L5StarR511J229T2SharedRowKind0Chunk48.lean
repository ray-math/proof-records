import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1979 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1983 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1986 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1991 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1994 : Erdos1011Row := ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1997 : Erdos1011Row := ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2003 : Erdos1011Row := ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2005 : Erdos1011Row := ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2008 : Erdos1011Row := ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2013 : Erdos1011Row := ⟨[(58, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2021 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2024 : Erdos1011Row := ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk48 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1979,n41SharedS10A6L5StarR511J229T2Kind0Row1983,n41SharedS10A6L5StarR511J229T2Kind0Row1986,n41SharedS10A6L5StarR511J229T2Kind0Row1991,n41SharedS10A6L5StarR511J229T2Kind0Row1994,n41SharedS10A6L5StarR511J229T2Kind0Row1997,n41SharedS10A6L5StarR511J229T2Kind0Row2003,n41SharedS10A6L5StarR511J229T2Kind0Row2005,n41SharedS10A6L5StarR511J229T2Kind0Row2008,n41SharedS10A6L5StarR511J229T2Kind0Row2013,n41SharedS10A6L5StarR511J229T2Kind0Row2021,n41SharedS10A6L5StarR511J229T2Kind0Row2024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk48_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1979, 1983, 1986, 1991, 1994, 1997, 2003, 2005, 2008, 2013, 2021, 2024] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk48, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk48_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1979_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1979 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1979_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1983_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1983 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1983_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1986_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1986 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1986_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1991_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1991 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1991_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1994_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1994 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1994_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1997_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1997 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1997_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2003_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2003 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2003_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2005_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2005 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2005_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2008_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2008 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2008_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2013_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2013 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2013_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2021_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2021 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2021_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2024_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2024 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2024_sub
end ProofLab.Erdos1011N41
