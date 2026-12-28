import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row1009 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1029 : Erdos1011Row := ⟨[(26, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1030 : Erdos1011Row := ⟨[(27, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1031 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1034 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1041 : Erdos1011Row := ⟨[(6, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1042 : Erdos1011Row := ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1043 : Erdos1011Row := ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1045 : Erdos1011Row := ⟨[(26, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1046 : Erdos1011Row := ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1047 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1048 : Erdos1011Row := ⟨[(56, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk7 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row1009,n41SharedS10A6L5StarR63J37T2Kind0Row1029,n41SharedS10A6L5StarR63J37T2Kind0Row1030,n41SharedS10A6L5StarR63J37T2Kind0Row1031,n41SharedS10A6L5StarR63J37T2Kind0Row1034,n41SharedS10A6L5StarR63J37T2Kind0Row1041,n41SharedS10A6L5StarR63J37T2Kind0Row1042,n41SharedS10A6L5StarR63J37T2Kind0Row1043,n41SharedS10A6L5StarR63J37T2Kind0Row1045,n41SharedS10A6L5StarR63J37T2Kind0Row1046,n41SharedS10A6L5StarR63J37T2Kind0Row1047,n41SharedS10A6L5StarR63J37T2Kind0Row1048]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk7_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [1009, 1029, 1030, 1031, 1034, 1041, 1042, 1043, 1045, 1046, 1047, 1048] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk7, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1009_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1009 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1009_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1029_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1029 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1029_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1030_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1030 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1030_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1031_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1031 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1031_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1034_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1034 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1034_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1041_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1041 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1041_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1042_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1042 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1042_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1043_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1043 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1043_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1045_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1045 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1045_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1046_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1046 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1046_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1047_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1047 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1047_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1048_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1048 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1048_sub
end ProofLab.Erdos1011N41
