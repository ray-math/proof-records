import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row88 : Erdos1011Row := ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row89 : Erdos1011Row := ⟨[(39, (1 : Int)), (49, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row125 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (14 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row129 : Erdos1011Row := ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row131 : Erdos1011Row := ⟨[(57, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row132 : Erdos1011Row := ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row133 : Erdos1011Row := ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row134 : Erdos1011Row := ⟨[(58, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row136 : Erdos1011Row := ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row137 : Erdos1011Row := ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk3 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row86,n41SharedS10A6L5StarR63J37T2Kind0Row87,n41SharedS10A6L5StarR63J37T2Kind0Row88,n41SharedS10A6L5StarR63J37T2Kind0Row89,n41SharedS10A6L5StarR63J37T2Kind0Row125,n41SharedS10A6L5StarR63J37T2Kind0Row129,n41SharedS10A6L5StarR63J37T2Kind0Row131,n41SharedS10A6L5StarR63J37T2Kind0Row132,n41SharedS10A6L5StarR63J37T2Kind0Row133,n41SharedS10A6L5StarR63J37T2Kind0Row134,n41SharedS10A6L5StarR63J37T2Kind0Row136,n41SharedS10A6L5StarR63J37T2Kind0Row137]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk3_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [86, 87, 88, 89, 125, 129, 131, 132, 133, 134, 136, 137] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk3, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row86_sub : n41SharedS10A6L5StarR63J37T2Kind0Row86 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row86_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row87_sub : n41SharedS10A6L5StarR63J37T2Kind0Row87 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row87_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row88_sub : n41SharedS10A6L5StarR63J37T2Kind0Row88 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row88_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row89_sub : n41SharedS10A6L5StarR63J37T2Kind0Row89 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row89_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row125_sub : n41SharedS10A6L5StarR63J37T2Kind0Row125 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row125_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row129_sub : n41SharedS10A6L5StarR63J37T2Kind0Row129 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row129_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row131_sub : n41SharedS10A6L5StarR63J37T2Kind0Row131 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row131_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row132_sub : n41SharedS10A6L5StarR63J37T2Kind0Row132 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row132_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row133_sub : n41SharedS10A6L5StarR63J37T2Kind0Row133 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row133_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row134_sub : n41SharedS10A6L5StarR63J37T2Kind0Row134 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row134_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row136_sub : n41SharedS10A6L5StarR63J37T2Kind0Row136 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row136_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row137_sub : n41SharedS10A6L5StarR63J37T2Kind0Row137 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row137_sub
end ProofLab.Erdos1011N41
