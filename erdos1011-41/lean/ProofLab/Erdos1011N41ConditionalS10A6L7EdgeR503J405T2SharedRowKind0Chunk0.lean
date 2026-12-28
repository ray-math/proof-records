import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row0 : Erdos1011Row := ⟨[(2, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1 : Erdos1011Row := ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row2 : Erdos1011Row := ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row3 : Erdos1011Row := ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row5 : Erdos1011Row := ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row6 : Erdos1011Row := ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row7 : Erdos1011Row := ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row8 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row18 : Erdos1011Row := ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row19 : Erdos1011Row := ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row21 : Erdos1011Row := ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row0,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row2,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row3,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row5,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row6,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row7,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row8,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row15,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row18,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row19,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row21]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [0, 1, 2, 3, 5, 6, 7, 8, 15, 18, 19, 21] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row0_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row0 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row0_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row2_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row2 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row2_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row3_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row3 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row3_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row5_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row5 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row5_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row6_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row6 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row6_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row7_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row7 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row7_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row8_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row8 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row8_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row15_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row15 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row15_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row18_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row18 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row18_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row19_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row19 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row19_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row21_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row21 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row21_sub
end ProofLab.Erdos1011N41
