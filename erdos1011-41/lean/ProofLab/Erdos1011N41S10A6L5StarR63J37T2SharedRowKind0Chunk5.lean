import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row917 : Erdos1011Row := ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row918 : Erdos1011Row := ⟨[(18, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row919 : Erdos1011Row := ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row920 : Erdos1011Row := ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row921 : Erdos1011Row := ⟨[(78, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row931 : Erdos1011Row := ⟨[(6, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row932 : Erdos1011Row := ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row933 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row934 : Erdos1011Row := ⟨[(26, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row935 : Erdos1011Row := ⟨[(27, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row941 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row942 : Erdos1011Row := ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk5 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row917,n41SharedS10A6L5StarR63J37T2Kind0Row918,n41SharedS10A6L5StarR63J37T2Kind0Row919,n41SharedS10A6L5StarR63J37T2Kind0Row920,n41SharedS10A6L5StarR63J37T2Kind0Row921,n41SharedS10A6L5StarR63J37T2Kind0Row931,n41SharedS10A6L5StarR63J37T2Kind0Row932,n41SharedS10A6L5StarR63J37T2Kind0Row933,n41SharedS10A6L5StarR63J37T2Kind0Row934,n41SharedS10A6L5StarR63J37T2Kind0Row935,n41SharedS10A6L5StarR63J37T2Kind0Row941,n41SharedS10A6L5StarR63J37T2Kind0Row942]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk5_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [917, 918, 919, 920, 921, 931, 932, 933, 934, 935, 941, 942] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk5, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row917_sub : n41SharedS10A6L5StarR63J37T2Kind0Row917 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row917_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row918_sub : n41SharedS10A6L5StarR63J37T2Kind0Row918 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row918_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row919_sub : n41SharedS10A6L5StarR63J37T2Kind0Row919 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row919_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row920_sub : n41SharedS10A6L5StarR63J37T2Kind0Row920 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row920_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row921_sub : n41SharedS10A6L5StarR63J37T2Kind0Row921 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row921_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row931_sub : n41SharedS10A6L5StarR63J37T2Kind0Row931 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row931_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row932_sub : n41SharedS10A6L5StarR63J37T2Kind0Row932 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row932_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row933_sub : n41SharedS10A6L5StarR63J37T2Kind0Row933 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row933_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row934_sub : n41SharedS10A6L5StarR63J37T2Kind0Row934 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row934_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row935_sub : n41SharedS10A6L5StarR63J37T2Kind0Row935 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row935_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row941_sub : n41SharedS10A6L5StarR63J37T2Kind0Row941 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row941_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row942_sub : n41SharedS10A6L5StarR63J37T2Kind0Row942 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row942_sub
end ProofLab.Erdos1011N41
