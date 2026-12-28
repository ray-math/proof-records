import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row0 : Erdos1011Row := ⟨[(2, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1 : Erdos1011Row := ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row3 : Erdos1011Row := ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row4 : Erdos1011Row := ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row5 : Erdos1011Row := ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row6 : Erdos1011Row := ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row8 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row13 : Erdos1011Row := ⟨[(2, (1 : Int)), (8, (1 : Int)), (28, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row28 : Erdos1011Row := ⟨[(5, (1 : Int)), (8, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk0 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row0,n41SharedS10A6L5StarR511J229T2Kind0Row1,n41SharedS10A6L5StarR511J229T2Kind0Row3,n41SharedS10A6L5StarR511J229T2Kind0Row4,n41SharedS10A6L5StarR511J229T2Kind0Row5,n41SharedS10A6L5StarR511J229T2Kind0Row6,n41SharedS10A6L5StarR511J229T2Kind0Row8,n41SharedS10A6L5StarR511J229T2Kind0Row13,n41SharedS10A6L5StarR511J229T2Kind0Row15,n41SharedS10A6L5StarR511J229T2Kind0Row28,n41SharedS10A6L5StarR511J229T2Kind0Row36,n41SharedS10A6L5StarR511J229T2Kind0Row38]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk0_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [0, 1, 3, 4, 5, 6, 8, 13, 15, 28, 36, 38] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk0, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row0_sub : n41SharedS10A6L5StarR511J229T2Kind0Row0 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row0_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row3_sub : n41SharedS10A6L5StarR511J229T2Kind0Row3 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row3_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row4_sub : n41SharedS10A6L5StarR511J229T2Kind0Row4 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row4_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row5_sub : n41SharedS10A6L5StarR511J229T2Kind0Row5 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row5_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row6_sub : n41SharedS10A6L5StarR511J229T2Kind0Row6 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row6_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row8_sub : n41SharedS10A6L5StarR511J229T2Kind0Row8 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row8_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row13_sub : n41SharedS10A6L5StarR511J229T2Kind0Row13 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row13_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row15_sub : n41SharedS10A6L5StarR511J229T2Kind0Row15 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row15_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row28_sub : n41SharedS10A6L5StarR511J229T2Kind0Row28 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row28_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row36_sub : n41SharedS10A6L5StarR511J229T2Kind0Row36 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row36_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row38_sub : n41SharedS10A6L5StarR511J229T2Kind0Row38 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row38_sub
end ProofLab.Erdos1011N41
