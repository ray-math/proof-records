import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row943 : Erdos1011Row := ⟨[(38, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row944 : Erdos1011Row := ⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row945 : Erdos1011Row := ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row946 : Erdos1011Row := ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row970 : Erdos1011Row := ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row971 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row972 : Erdos1011Row := ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row973 : Erdos1011Row := ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row974 : Erdos1011Row := ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row975 : Erdos1011Row := ⟨[(78, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1007 : Erdos1011Row := ⟨[(6, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1008 : Erdos1011Row := ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk6 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row943,n41SharedS10A6L5StarR63J37T2Kind0Row944,n41SharedS10A6L5StarR63J37T2Kind0Row945,n41SharedS10A6L5StarR63J37T2Kind0Row946,n41SharedS10A6L5StarR63J37T2Kind0Row970,n41SharedS10A6L5StarR63J37T2Kind0Row971,n41SharedS10A6L5StarR63J37T2Kind0Row972,n41SharedS10A6L5StarR63J37T2Kind0Row973,n41SharedS10A6L5StarR63J37T2Kind0Row974,n41SharedS10A6L5StarR63J37T2Kind0Row975,n41SharedS10A6L5StarR63J37T2Kind0Row1007,n41SharedS10A6L5StarR63J37T2Kind0Row1008]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk6_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [943, 944, 945, 946, 970, 971, 972, 973, 974, 975, 1007, 1008] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk6, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row943_sub : n41SharedS10A6L5StarR63J37T2Kind0Row943 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row943_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row944_sub : n41SharedS10A6L5StarR63J37T2Kind0Row944 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row944_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row945_sub : n41SharedS10A6L5StarR63J37T2Kind0Row945 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row945_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row946_sub : n41SharedS10A6L5StarR63J37T2Kind0Row946 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row946_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row970_sub : n41SharedS10A6L5StarR63J37T2Kind0Row970 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row970_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row971_sub : n41SharedS10A6L5StarR63J37T2Kind0Row971 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row971_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row972_sub : n41SharedS10A6L5StarR63J37T2Kind0Row972 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row972_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row973_sub : n41SharedS10A6L5StarR63J37T2Kind0Row973 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row973_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row974_sub : n41SharedS10A6L5StarR63J37T2Kind0Row974 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row974_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row975_sub : n41SharedS10A6L5StarR63J37T2Kind0Row975 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row975_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1007_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1007 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1007_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1008_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1008 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1008_sub
end ProofLab.Erdos1011N41
