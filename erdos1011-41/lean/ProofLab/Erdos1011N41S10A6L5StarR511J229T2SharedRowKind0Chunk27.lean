import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row997 : Erdos1011Row := ⟨[(78, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1001 : Erdos1011Row := ⟨[(58, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1003 : Erdos1011Row := ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1009 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1012 : Erdos1011Row := ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1014 : Erdos1011Row := ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1015 : Erdos1011Row := ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1017 : Erdos1011Row := ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1018 : Erdos1011Row := ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1023 : Erdos1011Row := ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1031 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1034 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk27 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row997,n41SharedS10A6L5StarR511J229T2Kind0Row1001,n41SharedS10A6L5StarR511J229T2Kind0Row1003,n41SharedS10A6L5StarR511J229T2Kind0Row1009,n41SharedS10A6L5StarR511J229T2Kind0Row1012,n41SharedS10A6L5StarR511J229T2Kind0Row1014,n41SharedS10A6L5StarR511J229T2Kind0Row1015,n41SharedS10A6L5StarR511J229T2Kind0Row1017,n41SharedS10A6L5StarR511J229T2Kind0Row1018,n41SharedS10A6L5StarR511J229T2Kind0Row1023,n41SharedS10A6L5StarR511J229T2Kind0Row1031,n41SharedS10A6L5StarR511J229T2Kind0Row1034]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk27_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [997, 1001, 1003, 1009, 1012, 1014, 1015, 1017, 1018, 1023, 1031, 1034] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk27, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk27_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row997_sub : n41SharedS10A6L5StarR511J229T2Kind0Row997 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row997_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1001_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1001 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1001_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1003_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1003 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1003_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1009_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1009 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1009_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1012_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1012 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1012_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1014_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1014 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1014_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1015_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1015 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1015_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1017_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1017 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1017_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1018_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1018 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1018_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1023_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1023 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1023_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1031_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1031 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1031_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1034_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1034 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1034_sub
end ProofLab.Erdos1011N41
