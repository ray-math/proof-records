import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row0 : Erdos1011Row := ⟨[(2, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1 : Erdos1011Row := ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row3 : Erdos1011Row := ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row4 : Erdos1011Row := ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row5 : Erdos1011Row := ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row6 : Erdos1011Row := ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row8 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row13 : Erdos1011Row := ⟨[(2, (1 : Int)), (8, (1 : Int)), (28, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row19 : Erdos1011Row := ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row20 : Erdos1011Row := ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row24 : Erdos1011Row := ⟨[(4, (1 : Int)), (8, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row0,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row3,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row4,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row5,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row6,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row8,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row13,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row15,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row19,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row20,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row24]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [0, 1, 3, 4, 5, 6, 8, 13, 15, 19, 20, 24] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row0_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row0 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row0_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row3_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row3 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row3_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row4_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row4 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row4_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row5_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row5 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row5_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row6_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row6 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row6_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row8_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row8 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row8_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row13_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row13 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row13_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row15_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row15 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row15_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row19_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row19 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row19_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row20_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row20 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row20_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row24_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row24 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row24_sub
end ProofLab.Erdos1011N41
